use crate::gen_dsl::{GenDef, GenModule, GenModuleError, ScopeError, Sym, SymGen};

use super::SingletonSearch;
#[cfg(feature = "smt")]
use super::SmtPruningPass;
use super::framework::EraseAsgnValuesPass;
use super::prune_call_graph::prune_call_graph;
use super::{
    AnnotatePointeesPass, ApplyArrayMaxLengthPass, DestructArbitraryPass, DestructProductsPass,
    EachFusionPass, FlipIfsPass, ForEachGenerator, GenModulePass, GeneratorPass, HeapArgsPass,
    InlineGenPass, InlineMode, NormalizeScopesPass, PassOptions, PassProfile, PruneArgsPass,
    PruneReturnsPass, PruneUnsupportedPass, ReifyTreePass, ReorderPass, SimplifyGenPass,
    SinkArgsPass, SizeGeneratorsPass, SpecializeGuardedChoicesPass, SpecializeSingletonPass,
    TransformError, UnfoldPass, UnsupportedPath,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StagedGenModules {
    pub wire: GenModule,
    pub production: GenModule,
    pub unsupported: Vec<UnsupportedPath>,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum StageError {
    #[error(transparent)]
    Module(#[from] GenModuleError),
    #[error(transparent)]
    Transform(#[from] TransformError),
    #[error("generator {name:?} is not well scoped: {error}")]
    NotWellScoped { name: Sym, error: ScopeError },
}

stable_tokens! {
    enum Stage {
        Convert => "convert",
        DestructProducts => "destruct_products",
        PruneReturns => "prune_returns",
        PruneArgs => "prune_args",
        ReifyTree => "reify_tree",
        SizeGenerators => "size_generators",
        Wire => "wire",
        PruneUnsupported => "prune_unsupported",
        EraseAsgnValues => "erase_asgn_values",
        DestructArbitrary => "destruct_arbitrary",
        SinkArgs => "sink_args",
        Unfold => "unfold",
        NormalizeScopes => "normalize_scopes",
        SimplifyGen => "simplify_gen",
        InlineGen => "inline_gen",
        SimplifyPostInline => "simplify_post_inline",
        EachFusion => "each_fusion",
        ApplyArrayMaxLength => "apply_array_max_length",
        SimplifyPostFusion => "simplify_post_fusion",
        FlipIfs => "flip_ifs",
        SimplifyPostFlip => "simplify_post_flip",
        SpecializeGuardedChoices => "specialize_guarded_choices",
        Reorder => "reorder",
        SpecializeSingleton => "specialize_singleton",
        SimplifyFinal => "simplify_final",
        SpecializePostSweep => "specialize_post_sweep",
        SimplifyPostSpecialize => "simplify_post_specialize",
        NormalizeScopesFinal => "normalize_scopes_final",
        AnnotatePointees => "annotate_pointees",
        HeapArgs => "heap_args",
        SmtPruning => "smt_pruning",
    }
    no serde;
}

impl Stage {
    const fn carries_push_budget(self) -> bool {
        matches!(self, Self::SimplifyPostFlip)
    }
}

pub const OBSERVED_STAGES: [&str; Stage::COUNT] = Stage::TOKENS;

fn observe(
    observer: &mut dyn FnMut(&'static str, &Sym, &GenDef),
    stage: Stage,
    module: &GenModule,
) {
    for (name, def) in &module.defs {
        observer(stage.token(), name, def);
    }
}

fn apply<P: GenModulePass>(
    module: GenModule,
    mut pass: P,
    syms: &mut SymGen,
) -> Result<GenModule, StageError> {
    Ok(pass.transform(module, syms)?)
}

fn apply_if<P: GenModulePass>(
    module: GenModule,
    enabled: bool,
    pass: P,
    syms: &mut SymGen,
) -> Result<GenModule, StageError> {
    if enabled {
        apply(module, pass, syms)
    } else {
        Ok(module)
    }
}

fn prune(module: &mut GenModule) {
    prune_call_graph(&mut module.defs);
}

fn apply_pruned<P: GenModulePass>(
    module: GenModule,
    pass: P,
    syms: &mut SymGen,
) -> Result<GenModule, StageError> {
    let mut module = apply(module, pass, syms)?;
    prune(&mut module);
    Ok(module)
}

fn apply_pruned_if<P: GenModulePass>(
    module: GenModule,
    enabled: bool,
    pass: P,
    syms: &mut SymGen,
) -> Result<GenModule, StageError> {
    if enabled {
        apply_pruned(module, pass, syms)
    } else {
        Ok(module)
    }
}

fn sweep_if(
    module: GenModule,
    enabled: bool,
    stage: Stage,
    profile: PassProfile,
    options: PassOptions,
    syms: &mut SymGen,
    observer: &mut dyn FnMut(&'static str, &Sym, &GenDef),
) -> Result<GenModule, StageError> {
    let pass = SimplifyGenPass {
        passes: profile,
        options,
        stage: stage.token(),
        push: stage.carries_push_budget(),
    };
    let module = apply_pruned_if(module, enabled, pass, syms)?;
    observe(observer, stage, &module);
    Ok(module)
}

fn apply_each<P: GeneratorPass>(
    module: GenModule,
    mut pass: ForEachGenerator<P>,
    syms: &mut SymGen,
    stage: Stage,
    observer: &mut dyn FnMut(&'static str, &Sym, &GenDef),
) -> Result<GenModule, StageError> {
    Ok(pass.transform_observed(module, syms, &mut |name, def| {
        observer(stage.token(), name, def);
    })?)
}

fn apply_each_if<P: GeneratorPass>(
    module: GenModule,
    enabled: bool,
    pass: ForEachGenerator<P>,
    syms: &mut SymGen,
    stage: Stage,
    observer: &mut dyn FnMut(&'static str, &Sym, &GenDef),
) -> Result<GenModule, StageError> {
    if enabled {
        apply_each(module, pass, syms, stage, observer)
    } else {
        observe(observer, stage, &module);
        Ok(module)
    }
}

#[cfg(feature = "smt")]
fn apply_each_pruned_if<P: GeneratorPass>(
    module: GenModule,
    enabled: bool,
    mut pass: ForEachGenerator<P>,
    syms: &mut SymGen,
    stage: Stage,
    observer: &mut dyn FnMut(&'static str, &Sym, &GenDef),
) -> Result<GenModule, StageError> {
    let mut module = if enabled {
        pass.transform_observed(module, syms, &mut |_, _| {})?
    } else {
        module
    };
    if enabled {
        prune(&mut module);
    }
    observe(observer, stage, &module);
    Ok(module)
}

pub fn stage_module(
    mut module: GenModule,
    mut syms: SymGen,
    profile: PassProfile,
    options: PassOptions,
    observer: &mut dyn FnMut(&'static str, &Sym, &GenDef),
) -> Result<StagedGenModules, StageError> {
    module.validate()?;
    observe(observer, Stage::Convert, &module);

    tracing::debug!(
        pass = Stage::DestructProducts.token(),
        enabled = options.experimental_product_arg_destruction,
        "stage 1"
    );
    module = apply_if(
        module,
        options.experimental_product_arg_destruction,
        DestructProductsPass,
        &mut syms,
    )?;
    observe(observer, Stage::DestructProducts, &module);

    tracing::debug!(
        pass = Stage::PruneReturns.token(),
        enabled = options.experimental_return_pruning,
        "stage 1"
    );
    module = apply_pruned_if(
        module,
        options.experimental_return_pruning,
        PruneReturnsPass,
        &mut syms,
    )?;
    observe(observer, Stage::PruneReturns, &module);

    tracing::debug!(
        pass = Stage::PruneArgs.token(),
        enabled = options.experimental_arg_pruning,
        "stage 1"
    );
    module = apply_if(
        module,
        options.experimental_arg_pruning,
        PruneArgsPass,
        &mut syms,
    )?;
    observe(observer, Stage::PruneArgs, &module);

    tracing::debug!(pass = Stage::ReifyTree.token(), "choice-tree boundary");
    module = apply_each(
        module,
        ForEachGenerator(ReifyTreePass),
        &mut syms,
        Stage::ReifyTree,
        observer,
    )?;

    tracing::debug!(pass = Stage::SizeGenerators.token(), "stage 5");
    module = apply(module, SizeGeneratorsPass, &mut syms)?;
    observe(observer, Stage::SizeGenerators, &module);

    module.validate()?;
    let wire = module;
    observe(observer, Stage::Wire, &wire);
    let mut production = wire.clone();

    tracing::debug!(pass = Stage::PruneUnsupported.token(), "production");
    let mut prune_unsupported = PruneUnsupportedPass::default();
    production = apply_pruned(production, &mut prune_unsupported, &mut syms)?;
    observe(observer, Stage::PruneUnsupported, &production);
    let unsupported: Vec<UnsupportedPath> = prune_unsupported
        .found
        .into_iter()
        .filter(|path| production.generator(path.generator()).is_some())
        .collect();
    for path in &unsupported {
        tracing::debug!(?path, "unsupported path");
    }

    tracing::debug!(pass = Stage::EraseAsgnValues.token(), "production");
    production = apply_each(
        production,
        ForEachGenerator(EraseAsgnValuesPass),
        &mut syms,
        Stage::EraseAsgnValues,
        observer,
    )?;

    tracing::debug!(pass = Stage::DestructArbitrary.token(), "stage 1");
    production = apply_each(
        production,
        ForEachGenerator(DestructArbitraryPass),
        &mut syms,
        Stage::DestructArbitrary,
        observer,
    )?;

    tracing::debug!(
        pass = Stage::SinkArgs.token(),
        enabled = options.sink_args,
        "production"
    );
    production = apply_pruned_if(production, options.sink_args, SinkArgsPass, &mut syms)?;
    observe(observer, Stage::SinkArgs, &production);

    tracing::debug!(
        pass = Stage::Unfold.token(),
        max = options.max_unfolds,
        enabled = options.max_unfolds.is_some(),
        "stage 1"
    );
    production = apply_pruned_if(
        production,
        options.max_unfolds.is_some(),
        UnfoldPass {
            max: options.max_unfolds.unwrap_or(0),
        },
        &mut syms,
    )?;
    observe(observer, Stage::Unfold, &production);

    production = apply(production, NormalizeScopesPass, &mut syms)?;
    observe(observer, Stage::NormalizeScopes, &production);

    production = optimize(production, profile, options, &mut syms, observer)?;

    production = apply(production, NormalizeScopesPass, &mut syms)?;
    observe(observer, Stage::NormalizeScopesFinal, &production);

    production = apply(production, AnnotatePointeesPass, &mut syms)?;
    observe(observer, Stage::AnnotatePointees, &production);

    tracing::debug!(pass = Stage::HeapArgs.token(), "production");
    production = apply(production, HeapArgsPass, &mut syms)?;
    observe(observer, Stage::HeapArgs, &production);

    tracing::debug!(
        pass = Stage::SmtPruning.token(),
        enabled = options.smt_pruning,
        "stage 4"
    );
    #[cfg(feature = "smt")]
    {
        production = apply_each_pruned_if(
            production,
            options.smt_pruning,
            ForEachGenerator(SmtPruningPass),
            &mut syms,
            Stage::SmtPruning,
            observer,
        )?;
    }
    #[cfg(not(feature = "smt"))]
    {
        if options.smt_pruning {
            return Err(TransformError::SmtUnavailable.into());
        }
        observe(observer, Stage::SmtPruning, &production);
    }

    for (name, def) in &wire.defs {
        def.well_scoped()
            .map_err(|error| StageError::NotWellScoped {
                name: name.clone(),
                error,
            })?;
    }
    for (name, def) in &production.defs {
        def.well_scoped_reopenable()
            .map_err(|error| StageError::NotWellScoped {
                name: name.clone(),
                error,
            })?;
    }
    production.validate()?;

    Ok(StagedGenModules {
        wire,
        production,
        unsupported,
    })
}

fn optimize(
    mut module: GenModule,
    profile: PassProfile,
    options: PassOptions,
    syms: &mut SymGen,
    observer: &mut dyn FnMut(&'static str, &Sym, &GenDef),
) -> Result<GenModule, StageError> {
    let inline = options.inline != InlineMode::Nothing;

    module = sweep_if(
        module,
        true,
        Stage::SimplifyGen,
        profile,
        options,
        syms,
        observer,
    )?;

    tracing::debug!(
        pass = Stage::InlineGen.token(),
        mode = ?options.inline,
        enabled = inline,
        "stage 2"
    );
    module = apply_if(
        module,
        inline,
        InlineGenPass {
            mode: options.inline,
        },
        syms,
    )?;
    observe(observer, Stage::InlineGen, &module);

    module = sweep_if(
        module,
        inline,
        Stage::SimplifyPostInline,
        profile,
        options,
        syms,
        observer,
    )?;

    tracing::debug!(
        pass = Stage::EachFusion.token(),
        elected = profile.each_fusion,
        "stage 2"
    );
    module = apply_each_if(
        module,
        profile.each_fusion,
        ForEachGenerator(EachFusionPass),
        syms,
        Stage::EachFusion,
        observer,
    )?;

    tracing::debug!(
        pass = Stage::ApplyArrayMaxLength.token(),
        max = options.max_array_length,
        elected = profile.apply_array_max_length,
        "stage 2"
    );
    module = apply_each_if(
        module,
        profile.apply_array_max_length,
        ForEachGenerator(ApplyArrayMaxLengthPass {
            max_array_length: options.max_array_length,
        }),
        syms,
        Stage::ApplyArrayMaxLength,
        observer,
    )?;

    module = sweep_if(
        module,
        true,
        Stage::SimplifyPostFusion,
        profile,
        options,
        syms,
        observer,
    )?;

    tracing::debug!(pass = Stage::FlipIfs.token(), "stage 2");
    module = apply_each(
        module,
        ForEachGenerator(FlipIfsPass),
        syms,
        Stage::FlipIfs,
        observer,
    )?;

    module = sweep_if(
        module,
        true,
        Stage::SimplifyPostFlip,
        profile,
        options,
        syms,
        observer,
    )?;

    let guarded = profile.specialize_guarded_choices && options.specialize_guarded_choices;
    tracing::debug!(
        pass = Stage::SpecializeGuardedChoices.token(),
        elected = profile.specialize_guarded_choices,
        enabled = options.specialize_guarded_choices,
        "stage 2"
    );
    module = apply_each_if(
        module,
        guarded,
        ForEachGenerator(SpecializeGuardedChoicesPass),
        syms,
        Stage::SpecializeGuardedChoices,
        observer,
    )?;

    tracing::debug!(pass = Stage::Reorder.token(), "stage 2");
    module = apply_each(
        module,
        ForEachGenerator(ReorderPass),
        syms,
        Stage::Reorder,
        observer,
    )?;

    tracing::debug!(pass = Stage::SpecializeSingleton.token(), "stage 2");
    module = apply_each(
        module,
        ForEachGenerator(SpecializeSingletonPass {
            search: SingletonSearch::StopAtLet,
        }),
        syms,
        Stage::SpecializeSingleton,
        observer,
    )?;

    module = sweep_if(
        module,
        true,
        Stage::SimplifyFinal,
        profile,
        options,
        syms,
        observer,
    )?;

    tracing::debug!(pass = Stage::SpecializePostSweep.token(), "stage 2");
    module = apply_each(
        module,
        ForEachGenerator(SpecializeSingletonPass {
            search: SingletonSearch::StopAtLet,
        }),
        syms,
        Stage::SpecializePostSweep,
        observer,
    )?;

    module = sweep_if(
        module,
        true,
        Stage::SimplifyPostSpecialize,
        profile,
        options,
        syms,
        observer,
    )?;

    Ok(module)
}
