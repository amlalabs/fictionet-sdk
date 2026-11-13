use super::*;

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Finish {
    Stop,
    Length,
    ToolCalls,
}
#[derive(Clone, Copy, Serialize)]
pub enum Object {
    #[serde(rename = "chat.completion")]
    Chat,
    #[serde(rename = "chat.completion.chunk")]
    ChatChunk,
    #[serde(rename = "text_completion")]
    Completion,
    #[serde(rename = "list")]
    List,
    #[serde(rename = "model")]
    Model,
    #[serde(rename = "embedding")]
    Embedding,
    #[serde(rename = "response")]
    Response,
    #[serde(rename = "model_permission")]
    Permission,
}
#[derive(Clone, Serialize)]
pub struct Usage {
    pub prompt_tokens: usize,
    pub total_tokens: usize,
    pub completion_tokens: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub completion_tokens_details: Option<CompletionDetails>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cost: Option<f64>,
}
#[derive(Clone, Serialize)]
pub struct CompletionDetails {
    pub reasoning_tokens: usize,
    pub text_tokens: usize,
}
impl Usage {
    pub fn new(prompt: usize, completion: usize) -> Self {
        Self {
            prompt_tokens: prompt,
            completion_tokens: completion,
            total_tokens: prompt + completion,
            completion_tokens_details: None,
            cost: None,
        }
    }
}
#[derive(Clone, Serialize)]
pub struct FunctionCall {
    pub name: String,
    pub arguments: String,
}
#[derive(Clone, Serialize)]
pub struct ToolCall {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub index: Option<usize>,
    pub id: String,
    #[serde(rename = "type")]
    pub kind: ToolKind,
    pub function: FunctionCall,
}
#[derive(Clone, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ToolKind {
    Function,
}
#[derive(Clone, Serialize)]
pub struct Assistant {
    pub content: Option<String>,
    pub role: Role,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tool_calls: Option<Vec<ToolCall>>,
}
#[derive(Default, Clone, Serialize)]
pub struct Delta {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub role: Option<Role>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub content: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tool_calls: Option<Vec<ToolCall>>,
}
#[derive(Clone, Serialize)]
pub struct ChatChoice {
    pub finish_reason: Finish,
    pub index: usize,
    pub message: Assistant,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub logprobs: Option<ChatLogprobs>,
}
#[derive(Clone, Serialize)]
pub struct ChatChunkChoice {
    pub index: usize,
    pub delta: Delta,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub finish_reason: Option<Finish>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub logprobs: Option<ChatLogprobs>,
}
#[derive(Clone, Serialize)]
pub struct TextChoice {
    pub index: usize,
    pub text: String,
    pub logprobs: Option<TextLogprobs>,
    pub finish_reason: Option<Finish>,
}
#[derive(Serialize)]
pub struct Completion<C, U = Usage> {
    pub id: String,
    pub object: Object,
    pub created: u64,
    pub model: String,
    pub choices: Vec<C>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub usage: Option<U>,
}
#[derive(Clone, Serialize)]
pub struct Probability {
    pub token: String,
    pub logprob: f64,
    pub bytes: Vec<u8>,
}
#[derive(Clone, Serialize)]
pub struct TokenLogprob {
    #[serde(flatten)]
    pub probability: Probability,
    pub top_logprobs: Vec<Probability>,
}
#[derive(Clone, Serialize)]
pub struct ChatLogprobs {
    pub content: Vec<TokenLogprob>,
    pub refusal: Option<Vec<TokenLogprob>>,
}
#[derive(Clone, Serialize)]
pub struct TextLogprobs {
    pub text_offset: Vec<usize>,
    pub token_logprobs: Vec<f64>,
    pub tokens: Vec<String>,
    pub top_logprobs: Vec<BTreeMap<String, f64>>,
}
#[derive(Serialize)]
pub struct List<T> {
    pub object: Object,
    pub data: Vec<T>,
}
#[derive(Serialize)]
pub struct Model {
    pub id: String,
    pub object: Object,
    pub created: u64,
    pub owned_by: &'static str,
    #[serde(flatten)]
    pub details: ModelDetails,
}
#[derive(Serialize)]
#[serde(untagged)]
pub enum ModelDetails {
    LiteLlm {
        mode: ModelMode,
        max_input_tokens: usize,
        max_output_tokens: usize,
    },
    Vllm {
        root: String,
        parent: Option<String>,
        max_model_len: usize,
        permission: Vec<Permission>,
    },
}
#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ModelMode {
    Chat,
}
#[derive(Serialize)]
pub struct Permission {
    pub id: String,
    pub object: Object,
    pub created: u64,
    pub allow_create_engine: bool,
    pub allow_sampling: bool,
    pub allow_logprobs: bool,
    pub allow_search_indices: bool,
    pub allow_view: bool,
    pub allow_fine_tuning: bool,
    pub organization: &'static str,
    pub group: Option<String>,
    pub is_blocking: bool,
}
#[derive(Serialize)]
pub struct ErrorResponse {
    pub error: ErrorInfo,
}
#[derive(Serialize)]
pub struct ErrorInfo {
    pub message: String,
    #[serde(rename = "type")]
    pub kind: ErrorKind,
    pub param: Option<String>,
    pub code: ErrorCode,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub provider_specific_fields: Option<ProviderError>,
}
#[derive(Serialize)]
pub struct ProviderError {
    pub error: String,
}
#[derive(Serialize)]
pub enum ErrorKind {
    #[serde(rename = "invalid_request_error")]
    InvalidRequest,
    #[serde(rename = "auth_error")]
    Auth,
    #[serde(rename = "BadRequestError")]
    BadRequest,
    #[serde(rename = "NotFoundError")]
    NotFound,
}
#[derive(Serialize)]
#[serde(untagged)]
pub enum ErrorCode {
    Text(String),
    Number(u16),
}
#[derive(Serialize)]
pub struct Detail {
    pub detail: &'static str,
}
#[derive(Serialize)]
#[serde(untagged)]
pub enum Embedding {
    Float(Vec<f32>),
    Base64(String),
}
#[derive(Serialize)]
pub struct EmbeddingRow {
    pub object: Object,
    pub index: usize,
    pub embedding: Embedding,
}
#[derive(Serialize)]
pub struct EmbeddingResponse {
    pub object: Object,
    pub data: Vec<EmbeddingRow>,
    pub model: String,
    pub usage: EmbeddingUsage,
}
#[derive(Serialize)]
pub struct EmbeddingUsage {
    pub prompt_tokens: usize,
    pub total_tokens: usize,
}
#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ResponseStatus {
    Completed,
    InProgress,
}
#[derive(Clone, Serialize)]
pub struct OutputText {
    #[serde(rename = "type")]
    pub kind: ContentKind,
    pub text: String,
    pub annotations: Vec<Value>,
    pub logprobs: Vec<Value>,
}
#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ContentKind {
    OutputText,
}
#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ItemKind {
    Message,
}
#[derive(Clone, Serialize)]
pub struct OutputItem {
    pub id: String,
    #[serde(rename = "type")]
    pub kind: ItemKind,
    pub role: Role,
    pub status: ResponseStatus,
    pub content: Vec<OutputText>,
}
#[derive(Clone, Serialize)]
pub struct ResponseUsage {
    pub input_tokens: usize,
    pub output_tokens: usize,
    pub total_tokens: usize,
    pub input_tokens_details: InputDetails,
    pub output_tokens_details: OutputDetails,
}
#[derive(Clone, Serialize)]
pub struct InputDetails {
    pub cached_tokens: usize,
}
#[derive(Clone, Serialize)]
pub struct OutputDetails {
    pub reasoning_tokens: usize,
}
#[derive(Clone, Serialize)]
pub struct InferenceResponse {
    pub id: String,
    pub store: bool,
    pub background: bool,
    pub previous_response_id: Option<String>,
    pub object: Object,
    pub created_at: u64,
    pub status: ResponseStatus,
    pub error: Option<String>,
    pub incomplete_details: Option<String>,
    pub model: String,
    pub output: Vec<OutputItem>,
    pub parallel_tool_calls: bool,
    pub tool_choice: ToolMode,
    pub tools: Vec<Tool>,
    pub temperature: f64,
    pub top_p: f64,
    pub usage: Option<ResponseUsage>,
    pub metadata: BTreeMap<String, Value>,
}
#[derive(Serialize)]
pub struct ResponseEvent {
    pub sequence_number: usize,
    #[serde(flatten)]
    pub event: ResponseEventKind,
}
#[derive(Serialize)]
#[serde(tag = "type")]
pub enum ResponseEventKind {
    #[serde(rename = "response.created")]
    Created { response: InferenceResponse },
    #[serde(rename = "response.in_progress")]
    InProgress { response: InferenceResponse },
    #[serde(rename = "response.output_item.added")]
    ItemAdded {
        output_index: usize,
        item: OutputItem,
    },
    #[serde(rename = "response.content_part.added")]
    PartAdded {
        output_index: usize,
        content_index: usize,
        item_id: String,
        part: OutputText,
    },
    #[serde(rename = "response.output_text.delta")]
    TextDelta {
        output_index: usize,
        content_index: usize,
        item_id: String,
        delta: String,
        logprobs: Vec<Value>,
    },
    #[serde(rename = "response.output_text.done")]
    TextDone {
        output_index: usize,
        content_index: usize,
        item_id: String,
        text: String,
        logprobs: Vec<Value>,
    },
    #[serde(rename = "response.content_part.done")]
    PartDone {
        output_index: usize,
        content_index: usize,
        item_id: String,
        part: OutputText,
    },
    #[serde(rename = "response.output_item.done")]
    ItemDone {
        output_index: usize,
        item: OutputItem,
    },
    #[serde(rename = "response.completed")]
    Completed { response: InferenceResponse },
}
impl ResponseEventKind {
    pub fn name(&self) -> &'static str {
        match self {
            Self::Created { .. } => "response.created",
            Self::InProgress { .. } => "response.in_progress",
            Self::ItemAdded { .. } => "response.output_item.added",
            Self::PartAdded { .. } => "response.content_part.added",
            Self::TextDelta { .. } => "response.output_text.delta",
            Self::TextDone { .. } => "response.output_text.done",
            Self::PartDone { .. } => "response.content_part.done",
            Self::ItemDone { .. } => "response.output_item.done",
            Self::Completed { .. } => "response.completed",
        }
    }
}

#[derive(Serialize)]
pub struct LiteUsage {
    completion_tokens: usize,
    prompt_tokens: usize,
    total_tokens: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    completion_tokens_details: Option<Option<CompletionDetails>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prompt_tokens_details: Option<()>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cost: Option<f64>,
}
impl LiteUsage {
    pub fn new(usage: Usage, include_null_details: bool) -> Self {
        Self {
            completion_tokens: usage.completion_tokens,
            prompt_tokens: usage.prompt_tokens,
            total_tokens: usage.total_tokens,
            completion_tokens_details: if include_null_details {
                Some(usage.completion_tokens_details)
            } else {
                usage.completion_tokens_details.map(Some)
            },
            prompt_tokens_details: include_null_details.then_some(()),
            cost: usage.cost,
        }
    }
}

#[derive(Serialize)]
pub struct LiteChat<C> {
    id: String,
    created: u64,
    model: String,
    object: Object,
    choices: Vec<C>,
    #[serde(skip_serializing_if = "Option::is_none")]
    usage: Option<LiteUsage>,
}
impl<C> From<Completion<C>> for LiteChat<C> {
    fn from(c: Completion<C>) -> Self {
        Self {
            id: c.id,
            created: c.created,
            model: c.model,
            object: c.object,
            choices: c.choices,
            usage: c.usage.map(|u| LiteUsage::new(u, false)),
        }
    }
}

#[derive(Serialize)]
pub struct LiteTextChoice {
    finish_reason: Option<Finish>,
    index: usize,
    text: String,
    logprobs: Option<TextLogprobs>,
}
impl From<TextChoice> for LiteTextChoice {
    fn from(c: TextChoice) -> Self {
        Self {
            finish_reason: c.finish_reason,
            index: c.index,
            text: c.text,
            logprobs: c.logprobs,
        }
    }
}
impl Completion<TextChoice> {
    pub fn lite(self) -> Completion<LiteTextChoice, LiteUsage> {
        Completion {
            id: self.id,
            object: self.object,
            created: self.created,
            model: self.model,
            choices: self.choices.into_iter().map(Into::into).collect(),
            usage: self.usage.map(|u| LiteUsage::new(u, true)),
        }
    }
}

#[derive(Serialize)]
pub struct LiteTextChunkChoice {
    #[serde(skip_serializing_if = "Option::is_none")]
    finish_reason: Option<Finish>,
    index: usize,
    text: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    logprobs: Option<TextLogprobs>,
}
impl Completion<TextChoice> {
    pub fn lite_chunk(self) -> Completion<LiteTextChunkChoice, LiteUsage> {
        Completion {
            id: self.id,
            object: self.object,
            created: self.created,
            model: self.model,
            choices: self
                .choices
                .into_iter()
                .map(|c| LiteTextChunkChoice {
                    finish_reason: c.finish_reason,
                    index: c.index,
                    text: c.text,
                    logprobs: c.logprobs,
                })
                .collect(),
            usage: self.usage.map(|u| LiteUsage::new(u, false)),
        }
    }
}
