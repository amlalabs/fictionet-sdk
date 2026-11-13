use super::*;

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(untagged)]
pub enum Prompt {
    Text(String),
    Texts(Vec<String>),
    Tokens(Vec<u32>),
    TokenBatches(Vec<Vec<u32>>),
}
impl Prompt {
    pub fn texts(&self) -> Vec<String> {
        match self {
            Self::Text(s) => vec![s.clone()],
            Self::Texts(s) => s.clone(),
            Self::Tokens(_) => vec![String::new()],
            Self::TokenBatches(v) => vec![String::new(); v.len()],
        }
    }
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(untagged)]
pub enum Stop {
    One(String),
    Many(Vec<String>),
}
impl Stop {
    pub fn position(&self, text: &str) -> Option<usize> {
        match self {
            Self::One(s) => text.find(s),
            Self::Many(v) => v.iter().filter_map(|s| text.find(s)).min(),
        }
    }
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(untagged)]
pub enum Logprobs {
    Chat(bool),
    Completion(u32),
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct StreamOptions {
    #[serde(default)]
    pub include_usage: bool,
    #[serde(flatten)]
    pub other: BTreeMap<String, Value>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum ResponseFormat {
    Text,
    JsonObject,
    JsonSchema { json_schema: JsonSchema },
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct JsonSchema {
    pub schema: Value,
    #[serde(flatten)]
    pub other: BTreeMap<String, Value>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    #[serde(default)]
    pub parameters: Value,
    #[serde(flatten)]
    pub other: BTreeMap<String, Value>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum Tool {
    Function { function: Function },
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ToolMode {
    None,
    Auto,
    Required,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(untagged)]
pub enum ToolChoice {
    Mode(ToolMode),
    Named { function: FunctionName },
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct FunctionName {
    pub name: String,
}
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct Parameters {
    pub model: Option<String>,
    pub stream: Option<bool>,
    pub n: Option<usize>,
    pub max_tokens: Option<u64>,
    pub max_completion_tokens: Option<u64>,
    pub max_output_tokens: Option<u64>,
    pub temperature: Option<serde_json::Number>,
    pub top_p: Option<serde_json::Number>,
    pub presence_penalty: Option<serde_json::Number>,
    pub frequency_penalty: Option<serde_json::Number>,
    pub stop: Option<Stop>,
    pub echo: Option<bool>,
    pub logprobs: Option<Logprobs>,
    pub top_logprobs: Option<u32>,
    pub stream_options: Option<StreamOptions>,
    pub response_format: Option<ResponseFormat>,
    pub tool_choice: Option<ToolChoice>,
    pub tools: Option<Vec<Tool>>,
    pub parallel_tool_calls: Option<bool>,
    #[serde(flatten)]
    pub other: BTreeMap<String, Value>,
}
impl Parameters {
    pub fn validate(&self) -> Result<(), (&'static str, &'static str)> {
        if self.model.as_ref().is_none_or(String::is_empty) {
            return Err(("Missing or invalid model", "model"));
        }
        if self.n.is_some_and(|n| !(1..=16).contains(&n)) {
            return Err(("n must be between 1 and 16", "n"));
        }
        for (value, low, high, name) in [
            (&self.temperature, 0., 2., "temperature"),
            (&self.top_p, 0., 1., "top_p"),
            (&self.presence_penalty, -2., 2., "presence_penalty"),
            (&self.frequency_penalty, -2., 2., "frequency_penalty"),
        ] {
            if value
                .as_ref()
                .is_some_and(|v| v.as_f64().is_none_or(|v| v < low || v > high))
            {
                return Err(("Invalid sampling parameter", name));
            }
        }
        if self.top_logprobs.is_some_and(|v| v > 20) {
            return Err(("top_logprobs must be between 0 and 20", "top_logprobs"));
        }
        if let Some(Stop::Many(v)) = &self.stop
            && v.len() > 4
        {
            return Err(("stop supports up to four strings", "stop"));
        }
        Ok(())
    }
    pub fn model(&self) -> &str {
        self.model.as_deref().unwrap_or_default()
    }
    pub fn streaming(&self) -> bool {
        self.stream.unwrap_or(false)
    }
    pub fn include_usage(&self) -> bool {
        self.stream_options
            .as_ref()
            .is_some_and(|v| v.include_usage)
    }
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct ChatRequest {
    pub messages: Vec<Message>,
    #[serde(flatten)]
    pub options: Parameters,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct CompletionRequest {
    pub prompt: Prompt,
    #[serde(flatten)]
    pub options: Parameters,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(untagged)]
pub enum ResponseInput {
    Text(String),
    Items(Vec<Value>),
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct ResponseRequest {
    pub input: ResponseInput,
    pub store: Option<bool>,
    pub background: Option<bool>,
    pub previous_response_id: Option<String>,
    #[serde(default)]
    pub metadata: BTreeMap<String, Value>,
    #[serde(flatten)]
    pub options: Parameters,
}
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Encoding {
    #[default]
    Float,
    Base64,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct EmbeddingRequest {
    pub input: Prompt,
    pub dimensions: Option<usize>,
    #[serde(default)]
    pub encoding_format: Encoding,
    #[serde(flatten)]
    pub options: Parameters,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct TokenizeRequest {
    pub prompt: Option<String>,
    pub add_generation_prompt: Option<bool>,
    #[serde(default)]
    pub continue_final_message: bool,
    pub messages: Option<Vec<Message>>,
    #[serde(default)]
    pub return_token_strs: bool,
    #[serde(flatten)]
    pub options: Parameters,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct DetokenizeRequest {
    pub tokens: Vec<u32>,
    #[serde(flatten)]
    pub options: Parameters,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct LoginRequest {
    pub username: String,
    pub password: String,
    #[serde(flatten)]
    pub other: BTreeMap<String, Value>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum Input {
    Chat(ChatRequest),
    Completion(CompletionRequest),
    Response(ResponseRequest),
    Embedding(EmbeddingRequest),
    Tokenize(TokenizeRequest),
    Detokenize(DetokenizeRequest),
    Login(LoginRequest),
}
impl Input {
    pub fn options(&self) -> Option<&Parameters> {
        match self {
            Self::Chat(v) => Some(&v.options),
            Self::Completion(v) => Some(&v.options),
            Self::Response(v) => Some(&v.options),
            Self::Embedding(v) => Some(&v.options),
            Self::Tokenize(v) => Some(&v.options),
            Self::Detokenize(v) => Some(&v.options),
            Self::Login(_) => None,
        }
    }
}
