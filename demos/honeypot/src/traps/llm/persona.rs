use super::*;

pub(super) trait Persona {
    fn service(&self) -> Llm;
    fn model_name(&self) -> &'static str;
    fn route(&self, path: &str) -> Operation;
    fn discovery(&self, r: &TrapRequest<'_>, op: Operation) -> Option<Answer>;
    fn headers(
        &self,
        r: &TrapRequest<'_>,
        op: Operation,
        options: Option<&Parameters>,
        answer: &mut Answer,
    );
    fn error(
        &self,
        message: String,
        param: Option<&str>,
        status: StatusCode,
        provider: bool,
    ) -> Answer;
    fn invalid_input(&self, _: Operation, _: &[u8], error: &serde_json::Error) -> Answer {
        let message = if error.is_data() {
            error.to_string()
        } else {
            format!("Invalid JSON payload: {error}")
        };
        self.error(
            message,
            Some("request_body"),
            StatusCode::BAD_REQUEST,
            false,
        )
    }
    fn unknown_model(&self, op: Operation, model: &str) -> Answer;
    fn identifier(&self, r: &TrapRequest<'_>, prefix: &str) -> String;
    fn completion_prefix(&self) -> &'static str;
    fn empty_role_chunk(&self) -> bool;
    fn stream_usage(&self, usage: Usage) -> Usage;
    fn chat_answer(&self, completion: Completion<ChatChoice>) -> Answer;
    fn text_answer(&self, completion: Completion<TextChoice>) -> Answer {
        json_answer(completion)
    }
    fn text_chunk(&self, source: &EventSource, completion: Completion<TextChoice>) {
        send(source, completion);
    }
    fn response_request(&self, _: &ResponseRequest) -> Option<Answer> {
        None
    }
    fn response_store(&self, request: &ResponseRequest) -> bool {
        request.store.unwrap_or(true)
    }
    fn chat_chunk(&self, source: &EventSource, completion: Completion<ChatChunkChoice>) {
        send(source, completion);
    }
}
pub(super) struct LiteLlm;
pub(super) struct Vllm;
const MODEL_ID: &str = "e971753dfbd4e3abc2ff055af4fa43dfb70e6ca2899977537385f21a44c91d63";
fn inference(path: &str) -> Option<Operation> {
    Some(match path {
        "/chat/completions" => Operation::Chat,
        "/completions" => Operation::Completion,
        "/responses" => Operation::Responses,
        "/embeddings" => Operation::Embeddings,
        "/models" => Operation::Models,
        _ => return None,
    })
}
fn inference_operation(op: Operation) -> bool {
    matches!(
        op,
        Operation::Chat | Operation::Completion | Operation::Responses | Operation::Embeddings
    )
}
impl Persona for LiteLlm {
    fn service(&self) -> Llm {
        Llm::LiteLlm
    }
    fn model_name(&self) -> &'static str {
        "gpt-4o"
    }
    fn route(&self, path: &str) -> Operation {
        if let Some(operation) =
            inference(path).or_else(|| path.strip_prefix("/v1").and_then(inference))
        {
            return operation;
        }
        match path {
            "/" => Operation::Root,
            "/openapi.json" => Operation::OpenApi,
            "/ui" | "/ui/" => Operation::LoginPage,
            "/login" => Operation::Login,
            "/model/info" | "/v1/model/info" => Operation::ModelInfo,
            "/routes" => Operation::Routes,
            "/health/liveliness" | "/health/liveness" => Operation::Liveness,
            "/health/readiness" => Operation::Readiness,
            "/health" => Operation::Health,
            p if p.starts_with("/swagger/") => Operation::Swagger,
            p if p.starts_with("/models/") || p.starts_with("/v1/models/") => Operation::Model,
            _ => Operation::Unknown,
        }
    }
    fn discovery(&self, r: &TrapRequest<'_>, op: Operation) -> Option<Answer> {
        Some(match op {
            Operation::Root => Answer::new(Payload::Html(pages::swagger())),
            Operation::LoginPage => Answer::new(Payload::Html(pages::login())),
            Operation::Swagger => {
                pages::asset(r.path()).unwrap_or_else(|| detail("Not Found", StatusCode::NOT_FOUND))
            }
            Operation::Liveness => json_answer("I'm alive!"),
            Operation::Readiness => {
                #[derive(Serialize)]
                struct Ready {
                    status: &'static str,
                    db: &'static str,
                }
                json_answer(Ready {
                    status: "healthy",
                    db: "Not connected",
                })
            }
            Operation::Health => {
                #[derive(Serialize)]
                struct Endpoint {
                    model: &'static str,
                }
                #[derive(Serialize)]
                struct Health {
                    healthy_endpoints: Vec<Endpoint>,
                    unhealthy_endpoints: Vec<Endpoint>,
                    healthy_count: usize,
                    unhealthy_count: usize,
                }
                json_answer(Health {
                    healthy_endpoints: vec![Endpoint {
                        model: "openai/gpt-4o",
                    }],
                    unhealthy_endpoints: vec![],
                    healthy_count: 1,
                    unhealthy_count: 0,
                })
            }
            Operation::Models => {
                #[derive(Serialize)]
                struct Models {
                    data: Vec<Model>,
                    object: Object,
                }
                json_answer(Models {
                    data: vec![self.model(r)],
                    object: Object::List,
                })
            }
            Operation::Model => {
                let name = r.path().rsplit('/').next().unwrap_or_default();
                if name != self.model_name() {
                    self.unknown_model(op, name)
                } else {
                    json_answer(self.model(r))
                }
            }
            Operation::Login => self.error(
                "Master Key not set for Proxy. \
                 Please set Master Key to use Admin UI. \
                 Set `LITELLM_MASTER_KEY` in .env or set general_settings:master_key in config.yaml.  \
                 https://docs.litellm.ai/docs/proxy/virtual_keys. \
                 If set, use `--detailed_debug` to debug issue."
                    .into(),
                Some("master_key"),
                StatusCode::INTERNAL_SERVER_ERROR,
                false,
            ),
            Operation::ModelInfo => self.model_info(),
            Operation::Routes => json_answer(routes()),
            Operation::OpenApi => openapi(),
            _ => return None,
        })
    }
    fn headers(
        &self,
        r: &TrapRequest<'_>,
        op: Operation,
        options: Option<&Parameters>,
        a: &mut Answer,
    ) {
        if inference_operation(op)
            && (options.is_some()
                || r.body.is_empty()
                || serde_json::from_slice::<serde::de::IgnoredAny>(r.body).is_ok())
        {
            a.headers
                .push(("x-litellm-call-id", self.identifier(r, "").into_bytes()));
            if a.status.is_success() {
                let streaming = matches!(a.payload, Payload::Events(_));
                a.headers.extend([
                    ("x-litellm-model-id", MODEL_ID.as_bytes().to_vec()),
                    ("x-litellm-model-name", b"openai/gpt-4o".to_vec()),
                    (
                        "x-litellm-model-api-base",
                        b"https://api.openai.com".to_vec(),
                    ),
                    ("x-litellm-version", b"1.109.1".to_vec()),
                ]);
                let (input, output) = match &a.payload {
                    Payload::Json(v) => serde_json::from_value::<CostUsage>(v.clone())
                        .map(|v| {
                            (
                                v.usage.prompt_tokens as f64 * 0.0000025,
                                v.usage.completion_tokens as f64 * 0.00001,
                            )
                        })
                        .unwrap_or_default(),
                    _ => (0., 0.),
                };
                let cost = input + output;
                if !streaming {
                    a.headers
                        .push(("x-litellm-response-cost", cost.to_string().into_bytes()));
                }
                for (name, value) in [
                    ("x-litellm-response-cost-original", cost),
                    ("x-litellm-response-cost-discount-amount", 0.),
                    ("x-litellm-response-cost-margin-amount", 0.),
                    ("x-litellm-response-cost-margin-percent", 0.),
                    ("x-litellm-response-cost-input", input),
                    ("x-litellm-response-cost-output", output),
                    ("x-litellm-response-cost-tool-usage", 0.),
                    ("x-litellm-key-spend", cost),
                    (
                        "x-litellm-response-duration-ms",
                        3. + r.entropy.random_f64() * 12.,
                    ),
                    ("x-litellm-callback-duration-ms", 0.),
                ] {
                    a.headers.push((name, format!("{value:?}").into_bytes()));
                }
                a.headers.extend([
                    (
                        "x-litellm-model-group",
                        self.model_name().as_bytes().to_vec(),
                    ),
                    ("x-litellm-attempted-retries", b"0".to_vec()),
                    ("x-litellm-attempted-fallbacks", b"0".to_vec()),
                ]);
                if streaming {
                    a.headers.extend([
                        ("cache-control", b"no-cache".to_vec()),
                        ("x-accel-buffering", b"no".to_vec()),
                        ("content-type", b"text/event-stream; charset=utf-8".to_vec()),
                    ]);
                }
            } else {
                a.headers.extend([
                    ("x-litellm-response-cost", b"0".to_vec()),
                    ("x-litellm-key-spend", b"0.0".to_vec()),
                    ("content-type", b"application/json".to_vec()),
                ]);
            }
        }
        a.headers.extend([
            ("vary", b"Origin".to_vec()),
            ("x-frame-options", b"DENY".to_vec()),
            (
                "content-security-policy",
                b"frame-ancestors 'none'".to_vec(),
            ),
            ("x-content-type-options", b"nosniff".to_vec()),
        ]);
    }
    fn error(
        &self,
        message: String,
        param: Option<&str>,
        status: StatusCode,
        provider: bool,
    ) -> Answer {
        json_answer(ErrorResponse {
            error: ErrorInfo {
                provider_specific_fields: provider.then(|| ProviderError {
                    error: message.clone(),
                }),
                message,
                kind: if status == StatusCode::UNAUTHORIZED || param == Some("master_key") {
                    ErrorKind::Auth
                } else {
                    ErrorKind::InvalidRequest
                },
                param: param.map(str::to_owned),
                code: ErrorCode::Text(status.as_u16().to_string()),
            },
        })
        .status(status)
    }
    fn invalid_input(&self, op: Operation, body: &[u8], error: &serde_json::Error) -> Answer {
        let required = match op {
            Operation::Chat => "messages",
            Operation::Completion => "prompt",
            _ => "input",
        };
        if body.is_empty() || (error.is_data() && error.to_string().starts_with("missing field")) {
            let route = match op {
                Operation::Chat => "/chat/completions",
                Operation::Completion => "/completions",
                Operation::Responses => "/responses",
                Operation::Embeddings => "/embeddings",
                _ => "",
            };
            return self.error(
                format!("{route}: Missing required parameter: {required}"),
                Some(required),
                StatusCode::BAD_REQUEST,
                false,
            );
        }
        let message = if error.is_data() {
            error.to_string()
        } else {
            format!("Invalid JSON payload: {error}")
        };
        self.error(
            message,
            Some("request_body"),
            StatusCode::BAD_REQUEST,
            false,
        )
    }
    fn unknown_model(&self, op: Operation, model: &str) -> Answer {
        let route = match op {
            Operation::Chat => "/chat/completions",
            Operation::Completion => "/completions",
            Operation::Responses => "/responses",
            Operation::Embeddings => "/embeddings",
            _ => "/models",
        };
        self.error(
            format!(
                "{route}: Invalid model name passed in model={model}. \
                 Call `/v1/models` to view available models for your key."
            ),
            None,
            StatusCode::BAD_REQUEST,
            true,
        )
    }
    fn identifier(&self, r: &TrapRequest<'_>, prefix: &str) -> String {
        identifier(r, prefix, true)
    }
    fn completion_prefix(&self) -> &'static str {
        "chatcmpl-"
    }
    fn empty_role_chunk(&self) -> bool {
        false
    }
    fn stream_usage(&self, mut usage: Usage) -> Usage {
        usage.completion_tokens_details = Some(CompletionDetails {
            reasoning_tokens: 0,
            text_tokens: usage.completion_tokens,
        });
        usage.cost =
            Some(usage.prompt_tokens as f64 * 0.0000025 + usage.completion_tokens as f64 * 0.00001);
        usage
    }
    fn chat_answer(&self, completion: Completion<ChatChoice>) -> Answer {
        json_answer(LiteChat::from(completion))
    }
    fn chat_chunk(&self, source: &EventSource, completion: Completion<ChatChunkChoice>) {
        if completion.usage.is_some() {
            send(source, LiteChat::from(completion));
        } else {
            send(source, completion);
        }
    }
    fn text_answer(&self, completion: Completion<TextChoice>) -> Answer {
        json_answer(completion.lite())
    }
    fn text_chunk(&self, source: &EventSource, completion: Completion<TextChoice>) {
        send(source, completion.lite_chunk());
    }
}
#[derive(Deserialize)]
struct CostUsage {
    usage: CostTokens,
}
#[derive(Default, Deserialize)]
struct CostTokens {
    #[serde(default)]
    prompt_tokens: usize,
    #[serde(default)]
    completion_tokens: usize,
}
impl LiteLlm {
    fn model(&self, _: &TrapRequest<'_>) -> Model {
        Model {
            id: self.model_name().into(),
            object: Object::Model,
            created: 1677610602,
            owned_by: "openai",
            details: ModelDetails::LiteLlm {
                mode: ModelMode::Chat,
                max_input_tokens: 128000,
                max_output_tokens: 16384,
            },
        }
    }
    fn model_info(&self) -> Answer {
        #[derive(Serialize)]
        struct Models {
            data: Vec<Entry>,
        }
        #[derive(Serialize)]
        struct Entry {
            model_name: &'static str,
            litellm_params: ModelParams,
            model_info: Info,
        }
        #[derive(Serialize)]
        struct ModelParams {
            model: &'static str,
            api_base: &'static str,
        }
        #[derive(Serialize)]
        struct Info {
            id: &'static str,
            db_model: bool,
            mode: ModelMode,
            max_tokens: usize,
            max_input_tokens: usize,
            max_output_tokens: usize,
            input_cost_per_token: f64,
            output_cost_per_token: f64,
        }
        json_answer(Models {
            data: vec![Entry {
                model_name: self.model_name(),
                litellm_params: ModelParams {
                    model: "openai/gpt-4o",
                    api_base: "https://api.openai.com",
                },
                model_info: Info {
                    id: MODEL_ID,
                    db_model: false,
                    mode: ModelMode::Chat,
                    max_tokens: 16384,
                    max_input_tokens: 128000,
                    max_output_tokens: 16384,
                    input_cost_per_token: 0.0000025,
                    output_cost_per_token: 0.00001,
                },
            }],
        })
    }
}
impl Persona for Vllm {
    fn service(&self) -> Llm {
        Llm::OpenAi
    }
    fn model_name(&self) -> &'static str {
        "Qwen/Qwen2.5-0.5B-Instruct"
    }
    fn route(&self, path: &str) -> Operation {
        if let Some(op) = path.strip_prefix("/v1").and_then(inference) {
            return op;
        }
        match path {
            "/health" => Operation::Health,
            "/ping" => Operation::Ping,
            "/version" => Operation::Version,
            "/tokenize" => Operation::Tokenize,
            "/detokenize" => Operation::Detokenize,
            "/metrics" => Operation::Metrics,
            "/load" => Operation::Load,
            "/pooling" => Operation::Unsupported(Unsupported::Pooling),
            "/classify" => Operation::Unsupported(Unsupported::Classification),
            "/score" | "/v1/score" => Operation::Unsupported(Unsupported::Score),
            "/rerank" | "/v1/rerank" | "/v2/rerank" => Operation::Unsupported(Unsupported::Rerank),
            "/v1/audio/transcriptions" => Operation::Unsupported(Unsupported::Transcriptions),
            "/v1/audio/translations" => Operation::Unsupported(Unsupported::Translations),
            p if p.starts_with("/v1/responses/") && p.ends_with("/cancel") => {
                Operation::ResponseCancel
            }
            p if p.starts_with("/v1/responses/") => Operation::ResponseRetrieve,
            _ => Operation::Unknown,
        }
    }
    fn discovery(&self, r: &TrapRequest<'_>, op: Operation) -> Option<Answer> {
        Some(match op {
            Operation::Health | Operation::Ping => Answer::new(Payload::Empty),
            Operation::Version => {
                #[derive(Serialize)]
                struct Version {
                    version: &'static str,
                }
                json_answer(Version { version: "0.10.2" })
            }
            Operation::Load => {
                #[derive(Serialize)]
                struct Load {
                    server_load: usize,
                }
                json_answer(Load { server_load: 0 })
            }
            Operation::Models => json_answer(List {
                object: Object::List,
                data: vec![Model {
                    id: self.model_name().into(),
                    object: Object::Model,
                    created: r.unix_seconds,
                    owned_by: "vllm",
                    details: ModelDetails::Vllm {
                        root: self.model_name().into(),
                        parent: None,
                        max_model_len: 32768,
                        permission: vec![Permission {
                            id: self.identifier(r, "modelperm-"),
                            object: Object::Permission,
                            created: r.unix_seconds,
                            allow_create_engine: false,
                            allow_sampling: true,
                            allow_logprobs: true,
                            allow_search_indices: false,
                            allow_view: true,
                            allow_fine_tuning: false,
                            organization: "*",
                            group: None,
                            is_blocking: false,
                        }],
                    },
                }],
            }),
            Operation::Metrics => {
                let metrics = format!(
                    "# HELP vllm:num_requests_running Number of requests currently running on GPU.\n\
                     # TYPE vllm:num_requests_running gauge\n\
                     vllm:num_requests_running{{model_name=\"{model}\"}} 0.0\n\
                     # HELP vllm:num_requests_waiting Number of requests waiting to be processed.\n\
                     # TYPE vllm:num_requests_waiting gauge\n\
                     vllm:num_requests_waiting{{model_name=\"{model}\"}} 0.0\n",
                    model = self.model_name(),
                );
                let mut a = Answer::new(Payload::Bytes(metrics.into_bytes()));
                a.content_type = Some("text/plain; version=0.0.4; charset=utf-8");
                a
            }
            Operation::ResponseRetrieve | Operation::ResponseCancel => {
                let id = r.path().strip_prefix("/v1/responses/").unwrap_or_default();
                self.response_missing(id.strip_suffix("/cancel").unwrap_or(id))
            }
            Operation::Embeddings => self
                .error(
                    "The model does not support Embeddings API".into(),
                    None,
                    StatusCode::BAD_REQUEST,
                    false,
                )
                .status(StatusCode::OK),
            Operation::Unsupported(kind) => {
                let api = match kind {
                    Unsupported::Pooling => "Pooling",
                    Unsupported::Classification => "Classification",
                    Unsupported::Score => "Score",
                    Unsupported::Rerank => "Rerank (Score)",
                    Unsupported::Transcriptions => "Transcriptions",
                    Unsupported::Translations => "Translations",
                };
                self.error(
                    format!("The model does not support {api} API"),
                    None,
                    StatusCode::BAD_REQUEST,
                    false,
                )
                .status(StatusCode::OK)
            }
            _ => return None,
        })
    }
    fn headers(&self, _: &TrapRequest<'_>, _: Operation, _: Option<&Parameters>, a: &mut Answer) {
        a.headers.insert(0, ("server", b"uvicorn".to_vec()));
        if !matches!(a.payload, Payload::Empty) {
            let content_type = a.content_type.unwrap_or("application/json");
            a.headers
                .push(("content-type", content_type.as_bytes().to_vec()));
        }
    }
    fn error(&self, message: String, param: Option<&str>, status: StatusCode, _: bool) -> Answer {
        json_answer(ErrorResponse {
            error: ErrorInfo {
                message,
                kind: if status == StatusCode::NOT_FOUND {
                    ErrorKind::NotFound
                } else {
                    ErrorKind::BadRequest
                },
                param: param.map(str::to_owned),
                code: ErrorCode::Number(status.as_u16()),
                provider_specific_fields: None,
            },
        })
        .status(status)
    }
    fn unknown_model(&self, _: Operation, model: &str) -> Answer {
        self.error(
            format!("The model `{model}` does not exist."),
            None,
            StatusCode::NOT_FOUND,
            false,
        )
    }
    fn identifier(&self, r: &TrapRequest<'_>, prefix: &str) -> String {
        identifier(r, prefix, false)
    }
    fn completion_prefix(&self) -> &'static str {
        "cmpl-"
    }
    fn empty_role_chunk(&self) -> bool {
        true
    }
    fn stream_usage(&self, usage: Usage) -> Usage {
        usage
    }
    fn response_store(&self, _: &ResponseRequest) -> bool {
        false
    }
    fn response_request(&self, request: &ResponseRequest) -> Option<Answer> {
        if request.background.unwrap_or(false) {
            let message = if request.store == Some(false) {
                "background can only be used when `store` is true"
            } else {
                "This vLLM engine does not support `store=True` and therefore does not support the background mode. \
                 To enable these features, set the environment variable \
                 `VLLM_ENABLE_RESPONSES_API_STORE=1` when launching the vLLM server."
            };
            return Some(self.response_error(message.into(), StatusCode::BAD_REQUEST));
        }
        request
            .previous_response_id
            .as_ref()
            .map(|id| self.response_missing(id))
    }
    fn chat_chunk(&self, source: &EventSource, completion: Completion<ChatChunkChoice>) {
        #[derive(Serialize)]
        struct ChunkChoice {
            index: usize,
            delta: Delta,
            logprobs: Option<ChatLogprobs>,
            finish_reason: Option<Finish>,
            #[serde(skip_serializing_if = "Option::is_none")]
            stop_reason: Option<Option<u32>>,
            #[serde(skip_serializing_if = "Option::is_none")]
            token_ids: Option<Option<Vec<u32>>>,
        }
        #[derive(Serialize)]
        struct Chunk {
            #[serde(flatten)]
            completion: Completion<ChunkChoice>,
            #[serde(skip_serializing_if = "Option::is_none")]
            prompt_token_ids: Option<Option<Vec<u32>>>,
        }
        let first = completion.choices.iter().any(|c| c.delta.role.is_some());
        let choices = completion
            .choices
            .into_iter()
            .map(|c| {
                let finished = c.finish_reason.is_some();
                ChunkChoice {
                    index: c.index,
                    delta: c.delta,
                    logprobs: c.logprobs,
                    finish_reason: c.finish_reason,
                    stop_reason: finished.then_some(None),
                    token_ids: finished.then_some(None),
                }
            })
            .collect();
        send(
            source,
            Chunk {
                completion: Completion {
                    id: completion.id,
                    object: completion.object,
                    created: completion.created,
                    model: completion.model,
                    choices,
                    usage: completion.usage,
                },
                prompt_token_ids: first.then_some(None),
            },
        );
    }
    fn chat_answer(&self, completion: Completion<ChatChoice>) -> Answer {
        #[derive(Serialize)]
        struct VllmChoice {
            index: usize,
            message: VllmMessage,
            logprobs: Option<ChatLogprobs>,
            finish_reason: Finish,
            stop_reason: Option<String>,
            token_ids: Option<Vec<u32>>,
        }
        #[derive(Serialize)]
        struct VllmMessage {
            role: Role,
            content: Option<String>,
            tool_calls: Vec<ToolCall>,
            reasoning_content: Option<String>,
        }
        #[derive(Serialize)]
        struct VllmChat {
            id: String,
            object: Object,
            created: u64,
            model: String,
            choices: Vec<VllmChoice>,
            service_tier: Option<String>,
            system_fingerprint: Option<String>,
            usage: Option<Usage>,
            prompt_logprobs: Option<Value>,
            prompt_token_ids: Option<Vec<u32>>,
            kv_transfer_params: Option<Value>,
        }
        let choices = completion
            .choices
            .into_iter()
            .map(|c| VllmChoice {
                index: c.index,
                message: VllmMessage {
                    role: c.message.role,
                    content: c.message.content,
                    reasoning_content: None,
                    tool_calls: c.message.tool_calls.unwrap_or_default(),
                },
                logprobs: c.logprobs,
                finish_reason: c.finish_reason,
                stop_reason: None,
                token_ids: None,
            })
            .collect();
        let usage = completion.usage;
        json_answer(VllmChat {
            id: completion.id,
            object: completion.object,
            created: completion.created,
            model: completion.model,
            choices,
            service_tier: None,
            system_fingerprint: None,
            usage,
            prompt_logprobs: None,
            prompt_token_ids: None,
            kv_transfer_params: None,
        })
    }
}
#[derive(Serialize)]
struct Route {
    path: &'static str,
    methods: Vec<Method>,
    name: &'static str,
}
#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "UPPERCASE")]
enum Method {
    Get,
    Post,
}
fn routes() -> Vec<Route> {
    vec![
        Route {
            path: "/",
            methods: vec![Method::Get],
            name: "swagger_ui_html",
        },
        Route {
            path: "/openapi.json",
            methods: vec![Method::Get],
            name: "openapi",
        },
        Route {
            path: "/health/liveliness",
            methods: vec![Method::Get],
            name: "health_liveliness",
        },
        Route {
            path: "/health/readiness",
            methods: vec![Method::Get],
            name: "health_readiness",
        },
        Route {
            path: "/health",
            methods: vec![Method::Get],
            name: "health",
        },
        Route {
            path: "/v1/models",
            methods: vec![Method::Get],
            name: "model_list",
        },
        Route {
            path: "/models",
            methods: vec![Method::Get],
            name: "model_list",
        },
        Route {
            path: "/model/info",
            methods: vec![Method::Get],
            name: "model_info",
        },
        Route {
            path: "/v1/model/info",
            methods: vec![Method::Get],
            name: "model_info",
        },
        Route {
            path: "/chat/completions",
            methods: vec![Method::Post],
            name: "chat_completion",
        },
        Route {
            path: "/v1/chat/completions",
            methods: vec![Method::Post],
            name: "chat_completion",
        },
        Route {
            path: "/completions",
            methods: vec![Method::Post],
            name: "completion",
        },
        Route {
            path: "/v1/completions",
            methods: vec![Method::Post],
            name: "completion",
        },
        Route {
            path: "/responses",
            methods: vec![Method::Post],
            name: "responses",
        },
        Route {
            path: "/v1/responses",
            methods: vec![Method::Post],
            name: "responses",
        },
        Route {
            path: "/embeddings",
            methods: vec![Method::Post],
            name: "embeddings",
        },
        Route {
            path: "/v1/embeddings",
            methods: vec![Method::Post],
            name: "embeddings",
        },
        Route {
            path: "/ui/",
            methods: vec![Method::Get],
            name: "admin_ui",
        },
        Route {
            path: "/login",
            methods: vec![Method::Post],
            name: "login",
        },
        Route {
            path: "/routes",
            methods: vec![Method::Get],
            name: "routes",
        },
    ]
}
fn openapi() -> Answer {
    #[derive(Serialize)]
    struct Document {
        openapi: &'static str,
        info: Info,
        paths: BTreeMap<&'static str, BTreeMap<&'static str, Endpoint>>,
    }
    #[derive(Serialize)]
    struct Info {
        title: &'static str,
        version: &'static str,
    }
    #[derive(Serialize)]
    struct Endpoint {
        summary: &'static str,
        #[serde(rename = "operationId")]
        operation_id: String,
        responses: BTreeMap<&'static str, ResponseDescription>,
    }
    #[derive(Serialize)]
    struct ResponseDescription {
        description: &'static str,
    }
    let mut paths = BTreeMap::new();
    for route in routes() {
        for method in route.methods {
            let verb = match method {
                Method::Get => "get",
                Method::Post => "post",
            };
            paths
                .entry(route.path)
                .or_insert_with(BTreeMap::new)
                .insert(
                    verb,
                    Endpoint {
                        summary: route.name,
                        operation_id: format!("{}_{}", route.name, route.path.replace('/', "_")),
                        responses: BTreeMap::from([(
                            "200",
                            ResponseDescription {
                                description: "Successful Response",
                            },
                        )]),
                    },
                );
        }
    }
    json_answer(Document {
        openapi: "3.1.0",
        info: Info {
            title: "LiteLLM API",
            version: "1.109.1",
        },
        paths,
    })
}

impl Vllm {
    fn response_error(&self, message: String, status: StatusCode) -> Answer {
        json_answer(ErrorResponse {
            error: ErrorInfo {
                message,
                kind: ErrorKind::InvalidRequest,
                param: None,
                code: ErrorCode::Number(status.as_u16()),
                provider_specific_fields: None,
            },
        })
        .status(status)
    }
    fn response_missing(&self, id: &str) -> Answer {
        if id.starts_with("resp_") {
            self.response_error(
                format!("Response with id '{id}' not found."),
                StatusCode::NOT_FOUND,
            )
        } else {
            self.response_error(
                format!("Invalid 'response_id': '{id}'. Expected an ID that begins with 'resp'."),
                StatusCode::BAD_REQUEST,
            )
        }
    }
}
