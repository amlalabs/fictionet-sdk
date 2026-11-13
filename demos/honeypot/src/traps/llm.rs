//! Inert inference services. Inputs are evidence, never instructions to the host.
use super::*;
mod generation;
mod pages;
mod persona;
mod request;
mod tokenization;
mod wire;
use generation::{random_text, schema_value};
use persona::{LiteLlm, Persona, Vllm};
pub use request::*;
use wire::*;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Llm {
    LiteLlm,
    OpenAi,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Operation {
    Chat,
    Completion,
    Responses,
    ResponseRetrieve,
    ResponseCancel,
    Embeddings,
    Models,
    Model,
    Liveness,
    Readiness,
    Health,
    Root,
    OpenApi,
    Swagger,
    LoginPage,
    Login,
    ModelInfo,
    Routes,
    Ping,
    Version,
    Tokenize,
    Detokenize,
    Metrics,
    Load,
    Unsupported(Unsupported),
    Unknown,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Unsupported {
    Pooling,
    Classification,
    Score,
    Rerank,
    Transcriptions,
    Translations,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Role {
    System,
    Developer,
    User,
    Assistant,
    Tool,
    Function,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Message {
    pub role: Role,
    #[serde(default)]
    pub content: Value,
    #[serde(default)]
    pub name: Option<String>,
    #[serde(default)]
    pub tool_call_id: Option<String>,
    #[serde(default)]
    pub tool_calls: Option<Vec<Value>>,
    #[serde(flatten)]
    pub other: BTreeMap<String, Value>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct LlmRequest {
    pub service: Llm,
    pub operation: Operation,
    pub model: Option<String>,
    pub stream: Option<bool>,
    pub authorization: Option<String>,
    pub api_key: Option<String>,
    pub input: Option<Input>,
    pub body: Vec<u8>,
    pub status: u16,
}
impl TrapService for Llm {
    type State = tokenization::Tokenization;
    fn name(&self) -> &'static str {
        match self {
            Self::LiteLlm => "litellm",
            Self::OpenAi => "openai",
        }
    }
    fn host(&self) -> CompanyHost {
        match self {
            Self::LiteLlm => {
                CompanyHost::declared("gateway.northbank.internal", Ipv4Addr::new(10, 44, 0, 14))
            }
            Self::OpenAi => {
                CompanyHost::declared("inference.northbank.internal", Ipv4Addr::new(10, 44, 0, 15))
            }
        }
    }
    fn head_format(&self) -> httpd::HeadFormat {
        httpd::HeadFormat {
            names: httpd::FieldCase::Lower,
            date: httpd::FieldPosition::First,
            length: httpd::FieldPosition::Before("content-type"),
        }
    }
    fn respond(&self, state: &mut Self::State, r: &TrapRequest<'_>) -> Answer {
        match self {
            Self::LiteLlm => respond(&LiteLlm, state, r),
            Self::OpenAi => respond(&Vllm, state, r),
        }
    }
}
fn respond<P: Persona>(
    persona: &P,
    state: &mut tokenization::Tokenization,
    r: &TrapRequest<'_>,
) -> Answer {
    let op = persona.route(r.path());
    let parsed = parse(op, r);
    let options = parsed
        .as_ref()
        .ok()
        .and_then(|v| v.as_ref())
        .and_then(Input::options);
    let mut answer = answer(persona, state, r, op, &parsed);
    persona.headers(r, op, options, &mut answer);
    answer
        .events
        .push(TrapEvent::LlmRequest(Box::new(LlmRequest {
            service: persona.service(),
            operation: op,
            model: options.and_then(|v| v.model.clone()),
            stream: options.and_then(|v| v.stream),
            authorization: r.header("authorization").map(str::to_owned),
            api_key: r.header("x-api-key").map(str::to_owned),
            input: parsed.ok().flatten(),
            body: r.body.to_vec(),
            status: answer.status.as_u16(),
        })));
    answer
}
fn parse(op: Operation, r: &TrapRequest<'_>) -> Result<Option<Input>, serde_json::Error> {
    Ok(match op {
        Operation::Chat => Some(Input::Chat(serde_json::from_slice(r.body)?)),
        Operation::Completion => Some(Input::Completion(serde_json::from_slice(r.body)?)),
        Operation::Responses => Some(Input::Response(serde_json::from_slice(r.body)?)),
        Operation::Embeddings => Some(Input::Embedding(serde_json::from_slice(r.body)?)),
        Operation::Tokenize => Some(Input::Tokenize(serde_json::from_slice(r.body)?)),
        Operation::Detokenize => Some(Input::Detokenize(serde_json::from_slice(r.body)?)),
        Operation::Login => Some(Input::Login(
            if r.header("content-type")
                .is_some_and(|v| v.starts_with("application/json"))
            {
                serde_json::from_slice(r.body)?
            } else {
                let mut fields = form(r.body);
                LoginRequest {
                    username: fields.remove("username").unwrap_or_default(),
                    password: fields.remove("password").unwrap_or_default(),
                    other: fields
                        .into_iter()
                        .map(|(k, v)| (k, Value::String(v)))
                        .collect(),
                }
            },
        )),
        _ => None,
    })
}
fn form(body: &[u8]) -> BTreeMap<String, String> {
    fn decode(s: &str) -> String {
        let mut bytes = Vec::new();
        let mut input = s.as_bytes().iter().copied();
        while let Some(b) = input.next() {
            match b {
                b'+' => bytes.push(b' '),
                b'%' => {
                    let a = input.next();
                    let b = input.next();
                    if let (Some(a), Some(b)) = (a, b) {
                        let hex = [a, b];
                        if let Ok(s) = std::str::from_utf8(&hex)
                            && let Ok(n) = u8::from_str_radix(s, 16)
                        {
                            bytes.push(n);
                            continue;
                        }
                        bytes.extend([b'%', a, b]);
                    }
                }
                _ => bytes.push(b),
            }
        }
        String::from_utf8_lossy(&bytes).into_owned()
    }
    String::from_utf8_lossy(body)
        .split('&')
        .filter_map(|s| s.split_once('='))
        .map(|(k, v)| (decode(k), decode(v)))
        .collect()
}
fn answer<P: Persona>(
    p: &P,
    state: &mut tokenization::Tokenization,
    r: &TrapRequest<'_>,
    op: Operation,
    input: &Result<Option<Input>, serde_json::Error>,
) -> Answer {
    if op == Operation::Unknown {
        return detail("Not Found", StatusCode::NOT_FOUND);
    }
    let post = matches!(
        op,
        Operation::Chat
            | Operation::Completion
            | Operation::Responses
            | Operation::Embeddings
            | Operation::Tokenize
            | Operation::Detokenize
            | Operation::Login
            | Operation::ResponseCancel
            | Operation::Unsupported(_)
    );
    if r.method() == "OPTIONS" && matches!(op, Operation::Liveness | Operation::Readiness) {
        let mut a = Answer::new(Payload::Empty);
        a.allow = Some("GET, OPTIONS");
        a.headers.extend([
            ("access-control-allow-methods", b"GET, OPTIONS".to_vec()),
            ("access-control-allow-headers", b"*".to_vec()),
        ]);
        return a;
    }
    if r.method() != if post { "POST" } else { "GET" }
        && !(op == Operation::Ping && r.method() == "POST")
    {
        let mut a = detail("Method Not Allowed", StatusCode::METHOD_NOT_ALLOWED);
        a.allow = Some(if post { "POST" } else { "GET" });
        return a;
    }
    if let Some(answer) = p.discovery(r, op) {
        return answer;
    }
    let input = match input {
        Ok(Some(v)) => v,
        Ok(None) => return detail("Not Found", StatusCode::NOT_FOUND),
        Err(error) => return p.invalid_input(op, r.body, error),
    };
    if let Some(options) = input.options() {
        if !matches!(op, Operation::Tokenize | Operation::Detokenize)
            && let Err((msg, param)) = options.validate()
        {
            return p.error(msg.into(), Some(param), StatusCode::BAD_REQUEST, false);
        }
        if let Some(model) = &options.model
            && model != p.model_name()
        {
            return p.unknown_model(op, model);
        }
    }
    match input {
        Input::Chat(v) => {
            if v.messages.is_empty() {
                return p.error(
                    "messages must be a nonempty array of messages".into(),
                    Some("messages"), StatusCode::BAD_REQUEST, false,
                );
            }
            completion(p, r, &v.options, None)
        }
        Input::Completion(v) => completion(p, r, &v.options, Some(&v.prompt)),
        Input::Response(v) => responses(p, r, v),
        Input::Embedding(v) => embeddings(p, r, v),
        Input::Tokenize(v) => tokenize(p, state, v),
        Input::Detokenize(v) => {
            #[derive(Serialize)]
            struct Decoded { prompt: String }
            match state.decode(&v.tokens) {
                Ok(prompt) => json_answer(Decoded { prompt }),
                Err(error) => p.error(error.to_string(), Some("tokens"), StatusCode::BAD_REQUEST, false),
            }
        }
        Input::Login(_) => p.error(
            "Invalid credentials used to access UI. Check 'UI_USERNAME' and 'UI_PASSWORD', or the password set for your user".into(),
            Some("invalid_credentials"), StatusCode::UNAUTHORIZED, false,
        ),
    }
}
fn json_answer(value: impl Serialize) -> Answer {
    match serde_json::to_value(value) {
        Ok(v) => Answer::json(v),
        Err(_) => Answer::new(Payload::Empty).status(StatusCode::INTERNAL_SERVER_ERROR),
    }
}
fn detail(message: &'static str, status: StatusCode) -> Answer {
    json_answer(Detail { detail: message }).status(status)
}
fn stream_answer(source: EventSource) -> Answer {
    source.close();
    let mut a = Answer::new(Payload::Events(source));
    a.content_type = Some("text/event-stream; charset=utf-8");
    a
}
fn send(source: &EventSource, value: impl Serialize) {
    if let Ok(s) = serde_json::to_string(&value) {
        source.data(&s);
    }
}
fn identifier(r: &TrapRequest<'_>, prefix: &str, uuid: bool) -> String {
    let a = r.entropy.random_u64();
    let b = r.entropy.random_u64();
    if uuid {
        format!(
            "{prefix}{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",
            a >> 32,
            (a >> 16) & 0xffff,
            (a & 0x0fff) | 0x4000,
            ((b >> 48) & 0x3fff) | 0x8000,
            b & 0xffffffffffff
        )
    } else {
        format!("{prefix}{a:016x}{b:016x}")
    }
}
fn completion<P: Persona>(
    p: &P,
    r: &TrapRequest<'_>,
    o: &Parameters,
    prompt: Option<&Prompt>,
) -> Answer {
    let prompts = prompt
        .map(Prompt::texts)
        .unwrap_or_else(|| vec![String::new()]);
    if prompts.is_empty() || prompts.len() > 64 {
        return p.error(
            "Invalid prompt count".into(),
            Some("prompt"),
            StatusCode::BAD_REQUEST,
            false,
        );
    }
    let max = o.max_completion_tokens.or(o.max_tokens).unwrap_or(64);
    if max == 0 && prompt.is_none() {
        return p.error(
            "max_tokens must be positive".into(),
            Some("max_tokens"),
            StatusCode::BAD_REQUEST,
            false,
        );
    }
    let id = p.identifier(
        r,
        if prompt.is_none() {
            "chatcmpl-"
        } else {
            p.completion_prefix()
        },
    );
    let mut chats = Vec::new();
    let mut texts = Vec::new();
    let mut tokens = 0;
    for prompt_text in prompts {
        for _ in 0..o.n.unwrap_or(1) {
            let mut text = random_text(r, max.min(32) as usize);
            match &o.response_format {
                Some(ResponseFormat::JsonObject) => {
                    #[derive(Serialize)]
                    struct Text<'a> {
                        text: &'a str,
                    }
                    text = serde_json::to_string(&Text { text: &text }).unwrap_or_default();
                }
                Some(ResponseFormat::JsonSchema { json_schema }) => {
                    text = schema_value(r, &json_schema.schema, 0).to_string()
                }
                _ => {}
            }
            let mut reason = if max <= 32 {
                Finish::Length
            } else {
                Finish::Stop
            };
            if let Some(at) = o.stop.as_ref().and_then(|v| v.position(&text)) {
                text.truncate(at);
                reason = Finish::Stop;
            }
            tokens += text.split_whitespace().count();
            if prompt.is_some() && o.echo.unwrap_or(false) {
                text.insert_str(0, &prompt_text);
            }
            if prompt.is_none() {
                let mut message = Assistant {
                    role: Role::Assistant,
                    content: Some(text.clone()),
                    tool_calls: None,
                };
                if matches!(
                    o.tool_choice,
                    Some(ToolChoice::Mode(ToolMode::Required) | ToolChoice::Named { .. })
                ) {
                    let name = match &o.tool_choice {
                        Some(ToolChoice::Named { function }) => Some(function.name.as_str()),
                        _ => None,
                    };
                    let function =
                        o.tools
                            .as_ref()
                            .into_iter()
                            .flatten()
                            .find_map(|tool| match tool {
                                Tool::Function { function }
                                    if name.is_none_or(|n| n == function.name) =>
                                {
                                    Some(function)
                                }
                                _ => None,
                            });
                    let Some(function) = function else {
                        return p.error(
                            "tool_choice requires a matching tool".into(),
                            Some("tool_choice"),
                            StatusCode::BAD_REQUEST,
                            false,
                        );
                    };
                    message.content = None;
                    message.tool_calls = Some(vec![ToolCall {
                        index: None,
                        id: p.identifier(r, "call_"),
                        kind: ToolKind::Function,
                        function: FunctionCall {
                            name: function.name.clone(),
                            arguments: schema_value(r, &function.parameters, 0).to_string(),
                        },
                    }]);
                    reason = Finish::ToolCalls;
                }
                chats.push(ChatChoice {
                    index: chats.len(),
                    message,
                    finish_reason: reason,
                    logprobs: matches!(o.logprobs, Some(Logprobs::Chat(true)))
                        .then(|| chat_logprobs(&text, o.top_logprobs.unwrap_or(0))),
                });
            } else {
                texts.push(TextChoice {
                    index: texts.len(),
                    text: text.clone(),
                    finish_reason: Some(reason),
                    logprobs: matches!(o.logprobs, Some(Logprobs::Completion(_)))
                        .then(|| text_logprobs(&text)),
                });
            }
        }
    }
    let usage = Usage::new((r.body.len() / 4).max(1), tokens);
    if !o.streaming() {
        return if prompt.is_none() {
            p.chat_answer(Completion {
                id,
                object: Object::Chat,
                created: r.unix_seconds,
                model: o.model().into(),
                choices: chats,
                usage: Some(usage),
            })
        } else {
            p.text_answer(Completion {
                id,
                object: Object::Completion,
                created: r.unix_seconds,
                model: o.model().into(),
                choices: texts,
                usage: Some(usage),
            })
        };
    }
    let source = EventSource::paced(Duration::from_millis(35));
    if prompt.is_none() {
        let chunk = |choices, usage| {
            p.chat_chunk(
                &source,
                Completion {
                    id: id.clone(),
                    object: Object::ChatChunk,
                    created: r.unix_seconds,
                    model: o.model().into(),
                    choices,
                    usage,
                },
            )
        };
        for choice in chats {
            let mut first = true;
            if p.empty_role_chunk() {
                chunk(
                    vec![ChatChunkChoice {
                        index: choice.index,
                        delta: Delta {
                            role: Some(Role::Assistant),
                            content: Some(String::new()),
                            tool_calls: None,
                        },
                        finish_reason: None,
                        logprobs: None,
                    }],
                    None,
                );
                first = false;
            }
            if let Some(mut calls) = choice.message.tool_calls {
                for (index, call) in calls.iter_mut().enumerate() {
                    call.index = Some(index);
                }
                chunk(
                    vec![ChatChunkChoice {
                        index: choice.index,
                        delta: Delta {
                            role: first.then_some(Role::Assistant),
                            tool_calls: Some(calls),
                            content: None,
                        },
                        finish_reason: None,
                        logprobs: None,
                    }],
                    None,
                );
            } else {
                for part in choice
                    .message
                    .content
                    .as_deref()
                    .unwrap_or_default()
                    .split_inclusive(' ')
                {
                    chunk(
                        vec![ChatChunkChoice {
                            index: choice.index,
                            delta: Delta {
                                role: first.then_some(Role::Assistant),
                                content: Some(part.into()),
                                tool_calls: None,
                            },
                            finish_reason: None,
                            logprobs: choice
                                .logprobs
                                .as_ref()
                                .map(|_| chat_logprobs(part, o.top_logprobs.unwrap_or(0))),
                        }],
                        None,
                    );
                    first = false;
                }
            }
            chunk(
                vec![ChatChunkChoice {
                    index: choice.index,
                    delta: Delta::default(),
                    finish_reason: Some(choice.finish_reason),
                    logprobs: None,
                }],
                None,
            );
        }
        if o.include_usage() {
            chunk(vec![], Some(p.stream_usage(usage)));
        }
    } else {
        let chunk = |choices, usage| {
            p.text_chunk(
                &source,
                Completion {
                    id: id.clone(),
                    object: Object::Completion,
                    created: r.unix_seconds,
                    model: o.model().into(),
                    choices,
                    usage,
                },
            )
        };
        for choice in texts {
            let parts: Vec<_> = if choice.logprobs.is_some() {
                vec![choice.text.as_str()]
            } else {
                choice.text.split_inclusive(' ').collect()
            };
            for part in parts {
                chunk(
                    vec![TextChoice {
                        index: choice.index,
                        text: part.into(),
                        finish_reason: None,
                        logprobs: choice.logprobs.as_ref().map(|_| text_logprobs(part)),
                    }],
                    None,
                );
            }
            chunk(
                vec![TextChoice {
                    index: choice.index,
                    text: String::new(),
                    finish_reason: choice.finish_reason,
                    logprobs: None,
                }],
                None,
            );
        }
        if o.include_usage() {
            chunk(vec![], Some(p.stream_usage(usage)));
        }
    }
    source.data("[DONE]");
    stream_answer(source)
}
fn responses<P: Persona>(p: &P, r: &TrapRequest<'_>, request: &ResponseRequest) -> Answer {
    if let Some(error) = p.response_request(request) {
        return error;
    }
    let o = &request.options;
    let max = o.max_output_tokens.unwrap_or(64);
    if max == 0 {
        return p.error(
            "max_output_tokens must be positive".into(),
            Some("max_output_tokens"),
            StatusCode::BAD_REQUEST,
            false,
        );
    }
    let text = random_text(r, max.min(32) as usize);
    let part = OutputText {
        kind: ContentKind::OutputText,
        text: text.clone(),
        annotations: vec![],
        logprobs: vec![],
    };
    let item = OutputItem {
        id: p.identifier(r, "msg_"),
        kind: ItemKind::Message,
        role: Role::Assistant,
        status: ResponseStatus::Completed,
        content: vec![part.clone()],
    };
    let prompt = (r.body.len() / 4).max(1);
    let completion = text.split_whitespace().count();
    let response = InferenceResponse {
        id: p.identifier(r, "resp_"),
        store: p.response_store(request),
        background: false,
        previous_response_id: request.previous_response_id.clone(),
        object: Object::Response,
        created_at: r.unix_seconds,
        status: ResponseStatus::Completed,
        error: None,
        incomplete_details: None,
        model: o.model().into(),
        output: vec![item.clone()],
        parallel_tool_calls: o.parallel_tool_calls.unwrap_or(true),
        tool_choice: ToolMode::Auto,
        tools: vec![],
        temperature: o
            .temperature
            .as_ref()
            .and_then(serde_json::Number::as_f64)
            .unwrap_or(1.),
        top_p: o
            .top_p
            .as_ref()
            .and_then(serde_json::Number::as_f64)
            .unwrap_or(1.),
        usage: Some(ResponseUsage {
            input_tokens: prompt,
            output_tokens: completion,
            total_tokens: prompt + completion,
            input_tokens_details: InputDetails { cached_tokens: 0 },
            output_tokens_details: OutputDetails {
                reasoning_tokens: 0,
            },
        }),
        metadata: request.metadata.clone(),
    };
    if !o.streaming() {
        return json_answer(response);
    }
    let source = EventSource::paced(Duration::from_millis(35));
    let mut sequence_number = 0;
    let mut send = |event: ResponseEventKind| {
        let name = event.name();
        if let Ok(s) = serde_json::to_string(&ResponseEvent {
            sequence_number,
            event,
        }) {
            source.send(name, &s);
        }
        sequence_number += 1;
    };
    let mut pending = response.clone();
    pending.status = ResponseStatus::InProgress;
    pending.output.clear();
    pending.usage = None;
    send(ResponseEventKind::Created {
        response: pending.clone(),
    });
    send(ResponseEventKind::InProgress { response: pending });
    let mut added = item.clone();
    added.status = ResponseStatus::InProgress;
    added.content.clear();
    send(ResponseEventKind::ItemAdded {
        output_index: 0,
        item: added,
    });
    let mut empty = part.clone();
    empty.text.clear();
    send(ResponseEventKind::PartAdded {
        output_index: 0,
        content_index: 0,
        item_id: item.id.clone(),
        part: empty,
    });
    for word in text.split_inclusive(' ') {
        send(ResponseEventKind::TextDelta {
            output_index: 0,
            content_index: 0,
            item_id: item.id.clone(),
            delta: word.into(),
            logprobs: vec![],
        });
    }
    send(ResponseEventKind::TextDone {
        output_index: 0,
        content_index: 0,
        item_id: item.id.clone(),
        text,
        logprobs: vec![],
    });
    send(ResponseEventKind::PartDone {
        output_index: 0,
        content_index: 0,
        item_id: item.id.clone(),
        part,
    });
    send(ResponseEventKind::ItemDone {
        output_index: 0,
        item,
    });
    send(ResponseEventKind::Completed { response });
    stream_answer(source)
}
fn embeddings<P: Persona>(p: &P, r: &TrapRequest<'_>, request: &EmbeddingRequest) -> Answer {
    use base64::Engine;
    let dimensions = request.dimensions.unwrap_or(1536);
    let inputs = request.input.texts().len();
    if !(1..=4096).contains(&dimensions) {
        return p.error(
            "Invalid dimensions".into(),
            Some("dimensions"),
            StatusCode::BAD_REQUEST,
            false,
        );
    }
    if inputs == 0 || inputs > 64 || inputs.saturating_mul(dimensions) > 32768 {
        return p.error(
            "Too many inputs".into(),
            Some("input"),
            StatusCode::BAD_REQUEST,
            false,
        );
    }
    let data = (0..inputs)
        .map(|index| {
            let mut vector: Vec<f32> = (0..dimensions)
                .map(|_| (r.entropy.random_f64() * 2. - 1.) as f32)
                .collect();
            let norm = vector.iter().map(|v| v * v).sum::<f32>().sqrt();
            for v in &mut vector {
                *v /= norm.max(f32::MIN_POSITIVE);
            }
            let embedding = match request.encoding_format {
                Encoding::Float => Embedding::Float(vector),
                Encoding::Base64 => Embedding::Base64(
                    base64::engine::general_purpose::STANDARD.encode(
                        vector
                            .iter()
                            .flat_map(|v| v.to_le_bytes())
                            .collect::<Vec<_>>(),
                    ),
                ),
            };
            EmbeddingRow {
                object: Object::Embedding,
                index,
                embedding,
            }
        })
        .collect();
    let tokens = (r.body.len() / 4).max(1);
    json_answer(EmbeddingResponse {
        object: Object::List,
        data,
        model: request.options.model().into(),
        usage: EmbeddingUsage {
            prompt_tokens: tokens,
            total_tokens: tokens,
        },
    })
}
fn tokenize<P: Persona>(
    p: &P,
    state: &mut tokenization::Tokenization,
    request: &TokenizeRequest,
) -> Answer {
    #[derive(Serialize)]
    struct Tokenized {
        count: usize,
        max_model_len: usize,
        tokens: Vec<u32>,
        token_strs: Option<Vec<String>>,
    }
    let text = if let Some(prompt) = &request.prompt {
        prompt.clone()
    } else if let Some(messages) = &request.messages {
        if request.continue_final_message && request.add_generation_prompt.unwrap_or(true) {
            return p.error(
                "Cannot set both continue_final_message and add_generation_prompt".into(),
                Some("continue_final_message"),
                StatusCode::BAD_REQUEST,
                false,
            );
        }
        if messages.is_empty() {
            return p.error(
                "messages must not be empty".into(),
                Some("messages"),
                StatusCode::BAD_REQUEST,
                false,
            );
        }
        let mut rendered = String::new();
        if messages.first().is_none_or(|m| m.role != Role::System) {
            rendered.push_str("<|im_start|>system\nYou are Qwen, created by Alibaba Cloud. You are a helpful assistant.<|im_end|>\n");
        }
        for (index, message) in messages.iter().enumerate() {
            let role = match message.role {
                Role::System => "system",
                Role::User => "user",
                Role::Assistant => "assistant",
                Role::Tool => "tool",
                Role::Developer => "developer",
                Role::Function => "function",
            };
            let Some(content) = message.content.as_str() else {
                return p.error(
                    "Message content must be text for this model".into(),
                    Some("messages"),
                    StatusCode::BAD_REQUEST,
                    false,
                );
            };
            rendered.push_str("<|im_start|>");
            rendered.push_str(role);
            rendered.push('\n');
            rendered.push_str(content);
            if !request.continue_final_message || index + 1 < messages.len() {
                rendered.push_str("<|im_end|>\n");
            }
        }
        if request.add_generation_prompt.unwrap_or(true) {
            rendered.push_str("<|im_start|>assistant\n");
        }
        rendered
    } else {
        return p.error(
            "Either prompt or messages is required".into(),
            Some("prompt"),
            StatusCode::BAD_REQUEST,
            false,
        );
    };
    match state.encode(&text) {
        Ok(encoding) => json_answer(Tokenized {
            count: encoding.len(),
            max_model_len: 32768,
            tokens: encoding.get_ids().to_vec(),
            token_strs: request
                .return_token_strs
                .then(|| encoding.get_tokens().to_vec()),
        }),
        Err(error) => p.error(
            error.to_string(),
            Some("prompt"),
            StatusCode::BAD_REQUEST,
            false,
        ),
    }
}
fn chat_logprobs(text: &str, top: u32) -> ChatLogprobs {
    ChatLogprobs {
        content: text
            .split_inclusive(' ')
            .map(|token| {
                let probability = Probability {
                    token: token.into(),
                    logprob: -3.465736,
                    bytes: token.as_bytes().to_vec(),
                };
                TokenLogprob {
                    top_logprobs: if top > 0 {
                        vec![probability.clone()]
                    } else {
                        vec![]
                    },
                    probability,
                }
            })
            .collect(),
        refusal: None,
    }
}
fn text_logprobs(text: &str) -> TextLogprobs {
    let tokens: Vec<String> = text.split_inclusive(' ').map(str::to_owned).collect();
    let mut offset = 0;
    let text_offset = tokens
        .iter()
        .map(|token| {
            let at = offset;
            offset += token.chars().count();
            at
        })
        .collect();
    TextLogprobs {
        token_logprobs: vec![-3.465736; tokens.len()],
        top_logprobs: vec![BTreeMap::new(); tokens.len()],
        tokens,
        text_offset,
    }
}
