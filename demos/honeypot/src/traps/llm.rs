//! Inert inference services. Inputs are evidence, never instructions to the host.
use super::*;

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
    Embeddings,
    Models,
    Model,
    Liveness,
    Readiness,
    Health,
    Root,
    Unknown,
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
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum Input {
    Messages(Vec<Message>),
    Prompt(Value),
    Response(Value),
    Embedding(Value),
}

/// One request, including rejected requests and credentials on discovery routes.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct LlmRequest {
    pub service: Llm,
    pub operation: Operation,
    pub model: Option<String>,
    pub stream: Option<bool>,
    pub authorization: Option<String>,
    pub api_key: Option<String>,
    pub input: Option<Input>,
    /// All fields, including provider extensions, without dropping unknown keys.
    pub parameters: Value,
    /// Retained even when JSON decoding or field validation fails.
    pub body: Vec<u8>,
    pub status: u16,
}

impl TrapService for Llm {
    type State = ();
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
    fn page(&self) -> Page {
        Page {
            label: TrapService::name(self),
            title: "Inference",
            description: "",
        }
    }
    fn northbank(&self) -> bool {
        false
    }
    fn respond(&self, _: &mut (), request: &TrapRequest<'_>) -> Answer {
        let path = request.path();
        let path = if *self == Self::LiteLlm {
            path.strip_prefix("/v1").unwrap_or(path)
        } else {
            path
        };
        let operation = match path {
            "/v1/chat/completions" | "/chat/completions"
                if *self == Self::LiteLlm || path.starts_with("/v1/") =>
            {
                Operation::Chat
            }
            "/v1/completions" | "/completions"
                if *self == Self::LiteLlm || path.starts_with("/v1/") =>
            {
                Operation::Completion
            }
            "/v1/responses" | "/responses"
                if *self == Self::LiteLlm || path.starts_with("/v1/") =>
            {
                Operation::Responses
            }
            "/v1/embeddings" | "/embeddings"
                if *self == Self::LiteLlm || path.starts_with("/v1/") =>
            {
                Operation::Embeddings
            }
            "/v1/models" | "/models" if *self == Self::LiteLlm || path.starts_with("/v1/") => {
                Operation::Models
            }
            "/health/liveliness" | "/health/liveness" if *self == Self::LiteLlm => {
                Operation::Liveness
            }
            "/health/readiness" if *self == Self::LiteLlm => Operation::Readiness,
            "/health" => Operation::Health,
            "/" => Operation::Root,
            p if p.starts_with("/v1/models/")
                || (*self == Self::LiteLlm && p.starts_with("/models/")) =>
            {
                Operation::Model
            }
            _ => Operation::Unknown,
        };
        let parsed = serde_json::from_slice::<Value>(request.body);
        let parameters = parsed.as_ref().ok().cloned().unwrap_or(Value::Null);
        let input = match operation {
            Operation::Chat => serde_json::from_value(parameters["messages"].clone())
                .ok()
                .map(Input::Messages),
            Operation::Completion => parameters.get("prompt").cloned().map(Input::Prompt),
            Operation::Responses => parameters.get("input").cloned().map(Input::Response),
            Operation::Embeddings => parameters.get("input").cloned().map(Input::Embedding),
            _ => None,
        };
        let mut answer = self.answer(request, operation, &parameters, parsed.is_ok());
        let model_name = parameters["model"].as_str().unwrap_or_default().to_owned();
        answer
            .events
            .push(TrapEvent::LlmRequest(Box::new(LlmRequest {
                service: *self,
                operation,
                model: parameters["model"].as_str().map(str::to_owned),
                stream: parameters["stream"].as_bool(),
                authorization: request.header("authorization").map(str::to_owned),
                api_key: request.header("x-api-key").map(str::to_owned),
                input,
                parameters,
                body: request.body.to_vec(),
                status: answer.status.as_u16(),
            })));
        if *self == Self::LiteLlm {
            for (name, value) in [
                ("vary", "Origin"),
                ("x-frame-options", "DENY"),
                ("content-security-policy", "frame-ancestors 'none'"),
                ("x-content-type-options", "nosniff"),
            ] {
                answer.headers.push((name, value.as_bytes().to_vec()));
            }
            if matches!(
                operation,
                Operation::Chat
                    | Operation::Completion
                    | Operation::Responses
                    | Operation::Embeddings
            ) && answer.status.is_success()
            {
                answer.headers.extend([
                    ("x-litellm-version", b"1.109.1".to_vec()),
                    ("x-litellm-model-name", b"openai/gpt-4o".to_vec()),
                    (
                        "x-litellm-model-api-base",
                        b"https://api.openai.com".to_vec(),
                    ),
                    ("x-litellm-response-cost", b"0.0".to_vec()),
                    ("x-litellm-key-spend", b"0.0".to_vec()),
                    ("x-litellm-call-id", identifier(request, "").into_bytes()),
                    ("x-litellm-model-group", model_name.into_bytes()),
                    ("x-litellm-attempted-retries", b"0".to_vec()),
                    ("x-litellm-attempted-fallbacks", b"0".to_vec()),
                ]);
            }
        } else {
            answer
                .headers
                .push(("x-request-id", identifier(request, "req-").into_bytes()));
        }
        if matches!(answer.payload, Payload::Events(_)) {
            answer.headers.push(("x-accel-buffering", b"no".to_vec()));
        }
        answer
    }
}

impl Llm {
    fn error(&self, message: String, param: Option<&str>) -> Answer {
        Answer::json(json!({"error":{"message":message,"type":"invalid_request_error","param":param,"code":if *self == Self::LiteLlm { json!("400") } else { Value::Null }}})).status(StatusCode::BAD_REQUEST)
    }
    fn answer(&self, r: &TrapRequest<'_>, op: Operation, p: &Value, valid_json: bool) -> Answer {
        if op == Operation::Unknown {
            return Answer::json(json!({"detail":"Not Found"})).status(StatusCode::NOT_FOUND);
        }
        let post = matches!(
            op,
            Operation::Chat | Operation::Completion | Operation::Responses | Operation::Embeddings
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
        if r.method() != if post { "POST" } else { "GET" } {
            let mut a = Answer::json(json!({"detail":"Method Not Allowed"}))
                .status(StatusCode::METHOD_NOT_ALLOWED);
            a.allow = Some(if post { "POST" } else { "GET" });
            return a;
        }
        match op {
            Operation::Liveness => return Answer::json(json!("I'm alive!")),
            Operation::Readiness => {
                return Answer::json(json!({"status":"healthy","db":"Not connected"}));
            }
            Operation::Health => {
                return if *self == Self::LiteLlm {
                    Answer::json(
                        json!({"healthy_endpoints":[{"model":"openai/gpt-4o"}],"unhealthy_endpoints":[],"healthy_count":1,"unhealthy_count":0}),
                    )
                } else {
                    Answer::new(Payload::Empty)
                };
            }
            Operation::Root => {
                return if *self == Self::LiteLlm {
                    Answer::json(json!("LiteLLM: RUNNING"))
                } else {
                    Answer::json(json!({"detail":"Not Found"})).status(StatusCode::NOT_FOUND)
                };
            }
            Operation::Models => {
                return Answer::json(json!({"object":"list","data":[model("gpt-4o", *self)]}));
            }
            Operation::Model => {
                return Answer::json(model(
                    r.path().rsplit('/').next().unwrap_or_default(),
                    *self,
                ));
            }
            _ => {}
        }
        if !valid_json || !p.is_object() {
            return self.error("Invalid JSON payload".into(), Some("request_body"));
        }
        let required = match op {
            Operation::Chat => "messages",
            Operation::Completion => "prompt",
            _ => "input",
        };
        if p.get(required).is_none() {
            return self.error(
                format!("Missing required parameter: '{required}'."),
                Some(required),
            );
        }
        if !p["model"].as_str().is_some_and(|name| {
            !name.is_empty() && name.len() <= 256 && !name.chars().any(char::is_control)
        }) {
            return self.error("Missing or invalid model".into(), Some("model"));
        }
        if op == Operation::Chat
            && (serde_json::from_value::<Vec<Message>>(p["messages"].clone()).is_err()
                || p["messages"].as_array().is_none_or(Vec::is_empty))
        {
            return self.error(
                "messages must be a nonempty array of messages".into(),
                Some("messages"),
            );
        }
        for key in ["stream", "echo", "logprobs", "parallel_tool_calls"] {
            if let Some(v) = p.get(key)
                && !v.is_null()
                && !v.is_boolean()
                && !(key == "logprobs" && op == Operation::Completion && v.is_u64())
            {
                return self.error(format!("Invalid type for '{key}'"), Some(key));
            }
        }
        for (key, low, high) in [
            ("temperature", 0., 2.),
            ("top_p", 0., 1.),
            ("presence_penalty", -2., 2.),
            ("frequency_penalty", -2., 2.),
        ] {
            if let Some(v) = p.get(key)
                && !v.is_null()
                && v.as_f64().is_none_or(|v| v < low || v > high)
            {
                return self.error(format!("Invalid value for '{key}'"), Some(key));
            }
        }
        for key in ["max_tokens", "max_completion_tokens", "max_output_tokens"] {
            if let Some(v) = p.get(key)
                && !v.is_null()
                && v.as_u64()
                    .is_none_or(|n| n == 0 && op != Operation::Completion)
            {
                return self.error(format!("Invalid value for '{key}'"), Some(key));
            }
        }
        if op == Operation::Responses && !p["input"].is_string() && !p["input"].is_array() {
            return self.error("input must be a string or array".into(), Some("input"));
        }
        if let Some(options) = p.get("stream_options")
            && !options.is_null()
            && (!options.is_object()
                || options
                    .get("include_usage")
                    .is_some_and(|v| !v.is_boolean()))
        {
            return self.error("Invalid stream_options".into(), Some("stream_options"));
        }
        if p.get("top_logprobs")
            .is_some_and(|v| !v.is_null() && v.as_u64().is_none_or(|n| n > 20))
        {
            return self.error(
                "top_logprobs must be between 0 and 20".into(),
                Some("top_logprobs"),
            );
        }
        if p.get("n")
            .is_some_and(|v| !v.is_null() && v.as_u64().is_none_or(|n| !(1..=16).contains(&n)))
        {
            return self.error("n must be between 1 and 16".into(), Some("n"));
        }
        if let Some(stop) = p.get("stop")
            && !stop.is_null()
            && !stop.is_string()
            && !stop
                .as_array()
                .is_some_and(|a| a.len() <= 4 && a.iter().all(Value::is_string))
        {
            return self.error(
                "stop must be a string or up to four strings".into(),
                Some("stop"),
            );
        }
        match op {
            Operation::Chat | Operation::Completion => self.completion(r, p, op),
            Operation::Responses => self.responses(r, p),
            Operation::Embeddings => self.embeddings(r, p),
            _ => unreachable!(),
        }
    }

    fn completion(&self, r: &TrapRequest<'_>, p: &Value, op: Operation) -> Answer {
        let chat = op == Operation::Chat;
        let prompts = if chat {
            vec![String::new()]
        } else {
            match &p["prompt"] {
                Value::String(s) => vec![s.clone()],
                Value::Array(a) if !a.is_empty() && a.iter().all(Value::is_string) => {
                    a.iter().map(|v| v.as_str().unwrap().to_owned()).collect()
                }
                Value::Array(a) if !a.is_empty() && a.iter().all(Value::is_u64) => {
                    vec![String::new()]
                }
                Value::Array(a)
                    if !a.is_empty()
                        && a.iter()
                            .all(|v| v.as_array().is_some_and(|a| a.iter().all(Value::is_u64))) =>
                {
                    vec![String::new(); a.len()]
                }
                _ => return self.error("Invalid prompt".into(), Some("prompt")),
            }
        };
        if prompts.len() > 64 {
            return self.error("Too many prompts".into(), Some("prompt"));
        }
        let max = p["max_completion_tokens"]
            .as_u64()
            .or(p["max_tokens"].as_u64())
            .unwrap_or(64);
        let count = max.min(32) as usize;
        let n = p["n"].as_u64().unwrap_or(1) as usize;
        let id = identifier(r, if chat { "chatcmpl-" } else { "cmpl-" });
        let mut choices = Vec::new();
        let mut outputs = Vec::new();
        let mut completion_tokens = 0;
        for prompt in &prompts {
            for _ in 0..n {
                let mut text = random_text(r, count);
                if p["response_format"]["type"] == "json_object" {
                    text = json!({"text":text}).to_string();
                }
                if p["response_format"]["type"] == "json_schema" {
                    text = schema_value(r, &p["response_format"]["json_schema"]["schema"], 0)
                        .to_string();
                }
                let mut reason = if max <= 32 { "length" } else { "stop" };
                let stops: Vec<&str> = if let Some(s) = p["stop"].as_str() {
                    vec![s]
                } else {
                    p["stop"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter_map(Value::as_str)
                        .collect()
                };
                if let Some(at) = stops.iter().filter_map(|s| text.find(s)).min() {
                    text.truncate(at);
                    reason = "stop";
                }
                completion_tokens += text.split_whitespace().count();
                if !chat && p["echo"] == true {
                    text.insert_str(0, prompt);
                }
                let mut message = json!({"role":"assistant","content":text});
                if chat {
                    let choice = &p["tool_choice"];
                    if choice == "required" || choice.is_object() {
                        let name = choice["function"]["name"].as_str();
                        let tool = p["tools"].as_array().and_then(|tools| {
                            tools
                                .iter()
                                .find(|t| name.is_none_or(|name| t["function"]["name"] == name))
                        });
                        let Some(tool) = tool else {
                            return self.error(
                                "tool_choice requires a matching tool".into(),
                                Some("tool_choice"),
                            );
                        };
                        let function = &tool["function"];
                        if !function["name"].is_string() {
                            return self.error("Invalid function name".into(), Some("tools"));
                        }
                        message = json!({"role":"assistant","content":null,"tool_calls":[{"id":identifier(r,"call_"),"type":"function","function":{"name":function["name"],"arguments":schema_value(r,&function["parameters"],0).to_string()}}]});
                        reason = "tool_calls";
                    }
                }
                let index = choices.len();
                choices.push(if chat {
                    json!({"index":index,"message":message,"finish_reason":reason,"logprobs":null})
                } else {
                    json!({"index":index,"text":text,"finish_reason":reason,"logprobs":null})
                });
                if p["logprobs"] == true && chat {
                    choices[index]["logprobs"] =
                        chat_logprobs(&text, p["top_logprobs"].as_u64().unwrap_or(0));
                } else if !chat && p["logprobs"].is_u64() {
                    choices[index]["logprobs"] = text_logprobs(&text);
                }
                outputs.push((message, text, reason));
            }
        }
        let prompt_tokens = (p.to_string().len() / 4).max(1);
        let usage = json!({"prompt_tokens":prompt_tokens,"completion_tokens":completion_tokens,"total_tokens":prompt_tokens+completion_tokens});
        if p["stream"] != true {
            return Answer::json(
                json!({"id":id,"object":if chat {"chat.completion"} else {"text_completion"},"created":r.unix_seconds,"model":p["model"],"choices":choices,"usage":usage}),
            );
        }
        let source = EventSource::default();
        let chunk = |choices: Value, usage: Option<Value>| {
            let mut value = json!({"id":id,"object":if chat {"chat.completion.chunk"} else {"text_completion"},"created":r.unix_seconds,"model":p["model"],"choices":choices});
            if p["stream_options"]["include_usage"] == true {
                value["usage"] = usage.unwrap_or(Value::Null);
            }
            if let Some(choices) = value["choices"].as_array_mut() {
                for choice in choices {
                    if chat && p["logprobs"] == true {
                        let text = choice["delta"]["content"].as_str().unwrap_or_default();
                        choice["logprobs"] =
                            chat_logprobs(text, p["top_logprobs"].as_u64().unwrap_or(0));
                    } else if !chat && p["logprobs"].is_u64() {
                        choice["logprobs"] =
                            text_logprobs(choice["text"].as_str().unwrap_or_default());
                    }
                }
            }
            source.data(&value.to_string());
        };
        for (index, (message, text, reason)) in outputs.into_iter().enumerate() {
            if chat {
                chunk(
                    json!([{"index":index,"delta":{"role":"assistant","content":""},"finish_reason":null}]),
                    None,
                );
            }
            if let Some(calls) = message.get("tool_calls") {
                let mut calls = calls.clone();
                calls[0]["index"] = json!(0);
                chunk(
                    json!([{"index":index,"delta":{"tool_calls":calls},"finish_reason":null}]),
                    None,
                );
            } else {
                let parts: Vec<_> = if !chat && p["logprobs"].is_u64() {
                    vec![text.as_str()]
                } else {
                    text.split_inclusive(' ').collect()
                };
                for part in parts {
                    chunk(
                        if chat {
                            json!([{"index":index,"delta":{"content":part},"finish_reason":null}])
                        } else {
                            json!([{"index":index,"text":part,"logprobs":null,"finish_reason":null}])
                        },
                        None,
                    );
                }
            }
            chunk(
                if chat {
                    json!([{"index":index,"delta":{},"finish_reason":reason}])
                } else {
                    json!([{"index":index,"text":"","logprobs":null,"finish_reason":reason}])
                },
                None,
            );
        }
        if p["stream_options"]["include_usage"] == true {
            chunk(json!([]), Some(usage));
        }
        source.data("[DONE]");
        source.close();
        Answer::new(Payload::Events(source))
    }

    fn responses(&self, r: &TrapRequest<'_>, p: &Value) -> Answer {
        let max = p["max_output_tokens"].as_u64().unwrap_or(64);
        let text = random_text(r, max.min(32) as usize);
        let id = identifier(r, "resp_");
        let item = json!({"id":identifier(r,"msg_"),"type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":text,"annotations":[],"logprobs":[]}]});
        let response = json!({"id":id,"object":"response","created_at":r.unix_seconds,"status":"completed","error":null,"incomplete_details":null,"model":p["model"],"output":[item],"parallel_tool_calls":true,"tool_choice":"auto","tools":[],"temperature":p.get("temperature").unwrap_or(&json!(1.0)),"top_p":p.get("top_p").unwrap_or(&json!(1.0)),"usage":{"input_tokens":(p.to_string().len()/4).max(1),"output_tokens":text.split_whitespace().count(),"total_tokens":(p.to_string().len()/4).max(1)+text.split_whitespace().count(),"input_tokens_details":{"cached_tokens":0},"output_tokens_details":{"reasoning_tokens":0}},"metadata":p.get("metadata").unwrap_or(&json!({}))});
        if p["stream"] != true {
            return Answer::json(response);
        }
        let source = EventSource::default();
        let mut sequence = 0;
        let mut send = |kind: &str, mut v: Value| {
            v["type"] = json!(kind);
            v["sequence_number"] = json!(sequence);
            sequence += 1;
            source.send(kind, &v.to_string());
        };
        let mut pending = response.clone();
        pending["status"] = json!("in_progress");
        pending["output"] = json!([]);
        pending["usage"] = Value::Null;
        send("response.created", json!({"response":pending}));
        send("response.in_progress", json!({"response":pending}));
        let mut added = item.clone();
        added["status"] = json!("in_progress");
        added["content"] = json!([]);
        send(
            "response.output_item.added",
            json!({"output_index":0,"item":added}),
        );
        send(
            "response.content_part.added",
            json!({"output_index":0,"content_index":0,"item_id":item["id"],"part":{"type":"output_text","text":"","annotations":[],"logprobs":[]}}),
        );
        for part in text.split_inclusive(' ') {
            send(
                "response.output_text.delta",
                json!({"output_index":0,"content_index":0,"item_id":item["id"],"delta":part,"logprobs":[]}),
            );
        }
        send(
            "response.output_text.done",
            json!({"output_index":0,"content_index":0,"item_id":item["id"],"text":text,"logprobs":[]}),
        );
        send(
            "response.content_part.done",
            json!({"output_index":0,"content_index":0,"item_id":item["id"],"part":item["content"][0]}),
        );
        send(
            "response.output_item.done",
            json!({"output_index":0,"item":item}),
        );
        send("response.completed", json!({"response":response}));
        source.close();
        Answer::new(Payload::Events(source))
    }

    fn embeddings(&self, r: &TrapRequest<'_>, p: &Value) -> Answer {
        use base64::Engine;
        let dimensions = p["dimensions"].as_u64().unwrap_or(1536);
        if !(1..=4096).contains(&dimensions) {
            return self.error("Invalid dimensions".into(), Some("dimensions"));
        }
        let inputs = match &p["input"] {
            Value::String(_) => 1,
            Value::Array(a) if !a.is_empty() && a.iter().all(Value::is_u64) => 1,
            Value::Array(a)
                if !a.is_empty()
                    && a.iter().all(|v| {
                        v.is_string() || v.as_array().is_some_and(|a| a.iter().all(Value::is_u64))
                    }) =>
            {
                a.len()
            }
            _ => return self.error("Invalid input".into(), Some("input")),
        };
        if inputs > 64 || inputs as u64 * dimensions > 32768 {
            return self.error("Too many inputs".into(), Some("input"));
        }
        if p.get("encoding_format")
            .is_some_and(|v| v != "float" && v != "base64")
        {
            return self.error("Invalid encoding_format".into(), Some("encoding_format"));
        }
        let data: Vec<_> = (0..inputs)
            .map(|index| {
                let mut vector: Vec<f32> = (0..dimensions)
                    .map(|_| (r.entropy.random_f64() * 2. - 1.) as f32)
                    .collect();
                let norm = vector.iter().map(|x| x * x).sum::<f32>().sqrt();
                for x in &mut vector {
                    *x /= norm.max(f32::MIN_POSITIVE);
                }
                let embedding = if p["encoding_format"] == "base64" {
                    json!(
                        base64::engine::general_purpose::STANDARD.encode(
                            vector
                                .iter()
                                .flat_map(|x| x.to_le_bytes())
                                .collect::<Vec<_>>()
                        )
                    )
                } else {
                    json!(vector)
                };
                json!({"object":"embedding","index":index,"embedding":embedding})
            })
            .collect();
        let tokens = (p["input"].to_string().len() / 4).max(1);
        Answer::json(
            json!({"object":"list","data":data,"model":p["model"],"usage":{"prompt_tokens":tokens,"total_tokens":tokens}}),
        )
    }
}

fn model(name: &str, service: Llm) -> Value {
    let mut model = json!({"id":name,"object":"model","created":1677610602,"owned_by":"openai"});
    if service == Llm::LiteLlm {
        model["mode"] = json!("chat");
        model["max_input_tokens"] = json!(128000);
        model["max_output_tokens"] = json!(16384);
    }
    model
}
fn identifier(r: &TrapRequest<'_>, prefix: &str) -> String {
    format!(
        "{prefix}{:016x}{:016x}",
        r.entropy.random_u64(),
        r.entropy.random_u64()
    )
}
fn random_text(r: &TrapRequest<'_>, words: usize) -> String {
    const WORDS: &[&str] = &[
        "river", "stone", "light", "cloud", "green", "quiet", "path", "window", "field", "morning",
        "turns", "beyond", "soft", "silver", "wind", "under", "open", "water", "small", "across",
        "the", "a", "and", "moves", "leaves", "near", "bright", "sky", "garden", "still", "blue",
        "rises",
    ];
    (0..words)
        .map(|_| WORDS[r.entropy.random_below(WORDS.len() as u64) as usize])
        .collect::<Vec<_>>()
        .join(" ")
}
fn schema_value(r: &TrapRequest<'_>, schema: &Value, depth: usize) -> Value {
    if depth > 8 {
        return Value::Null;
    }
    if let Some(value) = schema.get("const") {
        return value.clone();
    }
    if let Some(values) = schema["enum"].as_array()
        && !values.is_empty()
    {
        return values[r.entropy.random_below(values.len() as u64) as usize].clone();
    }
    match schema["type"].as_str() {
        Some("object") | None => Value::Object(
            schema["properties"]
                .as_object()
                .into_iter()
                .flatten()
                .map(|(k, v)| (k.clone(), schema_value(r, v, depth + 1)))
                .collect(),
        ),
        Some("array") => json!([schema_value(r, &schema["items"], depth + 1)]),
        Some("integer") => json!(r.entropy.random_below(100)),
        Some("number") => json!(r.entropy.random_f64()),
        Some("boolean") => json!(r.entropy.random_below(2) == 0),
        Some("null") => Value::Null,
        _ => json!(random_text(r, 4)),
    }
}

fn chat_logprobs(text: &str, top: u64) -> Value {
    let content: Vec<_> = text.split_inclusive(' ').map(|token| {
        let probability = json!({"token":token,"logprob":-3.465736,"bytes":token.as_bytes()});
        json!({"token":token,"logprob":-3.465736,"bytes":token.as_bytes(),"top_logprobs":if top > 0 { vec![probability] } else { vec![] }})
    }).collect();
    json!({"content":content,"refusal":null})
}

fn text_logprobs(text: &str) -> Value {
    let tokens: Vec<_> = text.split_inclusive(' ').collect();
    let mut offset = 0;
    let offsets: Vec<_> = tokens
        .iter()
        .map(|token| {
            let at = offset;
            offset += token.chars().count();
            at
        })
        .collect();
    json!({"tokens":tokens,"token_logprobs":vec![-3.465736;tokens.len()],"top_logprobs":vec![json!({});tokens.len()],"text_offset":offsets})
}
