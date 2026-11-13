use std::sync::OnceLock;
use tokenizers::{Encoding, Tokenizer};

fn tokenizer() -> Result<&'static Tokenizer, String> {
    static TOKENIZER: OnceLock<Result<Tokenizer, String>> = OnceLock::new();
    TOKENIZER
        .get_or_init(|| {
            Tokenizer::from_bytes(include_bytes!("../../../assets/qwen/tokenizer.json"))
                .map_err(|error| error.to_string())
        })
        .as_ref()
        .map_err(Clone::clone)
}

pub fn encode(text: &str) -> Result<Encoding, String> {
    tokenizer()?
        .encode(text, false)
        .map_err(|error| error.to_string())
}

pub fn decode(tokens: &[u32]) -> Result<String, String> {
    tokenizer()?
        .decode(tokens, false)
        .map_err(|error| error.to_string())
}
