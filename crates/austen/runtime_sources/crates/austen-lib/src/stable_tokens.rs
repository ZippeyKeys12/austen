macro_rules! stable_tokens {
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident {
            $($(#[$vmeta:meta])* $variant:ident => $token:literal),+ $(,)?
        }
        $($clause:tt)*
    ) => {
        $(#[$meta])*
        #[derive(
            Debug,
            Clone,
            Copy,
            PartialEq,
            Eq,
            PartialOrd,
            Ord,
            Hash,
            strum::EnumIter,
        )]
        $vis enum $name {
            $($(#[$vmeta])* $variant),+
        }

        impl $name {
            #[allow(dead_code)]
            pub const COUNT: usize = [$($token),+].len();

            #[allow(dead_code)]
            pub const ALL: [$name; Self::COUNT] = [$($name::$variant),+];

            #[allow(dead_code)]
            pub const TOKENS: [&'static str; Self::COUNT] = [$($token),+];

            pub const fn token(self) -> &'static str {
                match self { $($name::$variant => $token),+ }
            }

            #[deny(unreachable_patterns)]
            #[allow(dead_code)]
            pub fn from_token(token: &str) -> Option<Self> {
                match token { $($token => Some($name::$variant),)+ _ => None }
            }
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(self.token())
            }
        }

        stable_tokens!(@clause $name [$($token),+] $($clause)*);
    };
    (@clause $name:ident [$($token:literal),+]) => {
        stable_tokens!(@serde $name, token => {
            $name::from_token(token).ok_or_else(|| {
                E::unknown_variant(token, &[$($token),+])
            })
        });
    };
    (@clause $name:ident [$($token:literal),+] no serde;) => {};
    (@clause $name:ident [$($token:literal),+] from_str $error:ty;) => {
        impl std::str::FromStr for $name {
            type Err = $error;

            fn from_str(token: &str) -> Result<Self, Self::Err> {
                Self::from_token(token).ok_or_else(|| <$error as From<&str>>::from(token))
            }
        }

        stable_tokens!(@serde $name, token => token.parse().map_err(E::custom));
    };
    (@serde $name:ident, $token:ident => $parse:expr) => {
        impl serde::Serialize for $name {
            fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
                s.serialize_str(self.token())
            }
        }

        impl<'de> serde::Deserialize<'de> for $name {
            fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                struct Visitor;

                impl serde::de::Visitor<'_> for Visitor {
                    type Value = $name;

                    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        f.write_str("a string")
                    }

                    fn visit_str<E: serde::de::Error>(self, $token: &str) -> Result<$name, E> {
                        $parse
                    }
                }

                d.deserialize_str(Visitor)
            }
        }
    };
}
