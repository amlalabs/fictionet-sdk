use tokenizers::{Encoding, Error, Tokenizer};

#[derive(Default)]
pub struct Tokenization {
    tokenizer: Option<Tokenizer>,
}

impl Tokenization {
    fn tokenizer(&mut self) -> Result<&Tokenizer, Error> {
        if self.tokenizer.is_none() {
            self.tokenizer = Some(Tokenizer::from_bytes(include_bytes!(
                "../../../assets/qwen/tokenizer.json"
            ))?);
        }
        Ok(self.tokenizer.as_ref().expect("the tokenizer was loaded"))
    }

    pub fn encode(&mut self, text: &str) -> Result<Encoding, Error> {
        self.tokenizer()?.encode(text, false)
    }

    pub fn decode(&mut self, tokens: &[u32]) -> Result<String, Error> {
        self.tokenizer()?.decode(tokens, false)
    }
}
