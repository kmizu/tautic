//! Short pages about the language for AI agents. They are the references of the `tautic` skill.

macro_rules! topics {
    ($($name:literal $about:literal)*) => {
        /// The topics with what each page is about.
        pub const TOPICS: &[(&str, &str)] = &[$(($name, $about)),*];

        pub fn page(topic: &str) -> Result<&'static str, String> {
            match topic {
                $($name => Ok(include_str!(concat!("../../../plugins/tautic/skills/tautic/references/", $name, ".md")).trim()),)*
                _ => {
                    let known: Vec<&str> = TOPICS.iter().map(|t| t.0).collect();
                    Err(format!("Unknown topic '{topic}'. Topics: {}", known.join(", ")))
                }
            }
        }
    };
}

topics! {
    "language" "syntax, types, imports and the mistakes to avoid. Read this first"
    "proofs" "properties, tactics by goal shape, induction, contracts"
    "programs" "console and file programs, tests, JSON, state machines, building"
    "services" "HTTP, TCP, PostgreSQL, SQLite and C libraries"
    "ownership" "rules for native code without a garbage collector"
    "errors" "error codes with their usual fix"
}
