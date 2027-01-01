//! Serve all hosts under the loopback origin chosen by the example.

use fictionet_web::{Bytes, Field, Reply, Request, Scheme, Shared, Site, Visit};
use fictionet_web_app_common::FormBody;
use fictionet_web_app_github::{API, GIST_RAW, GitHub, HOST, RAW};
use std::sync::Mutex;

pub struct Local<'a> {
    pub site: &'a Mutex<GitHub>,
    pub origin: String,
}

impl Local<'_> {
    fn target<'a>(&self, mut request: Request<'a>) -> Request<'a> {
        let (host, path) = match request.path_and_query {
            "/api/graphql" => (API, "/graphql"),
            url if url.starts_with("/api/v3/") => (API, &url[7..]),
            url if url.starts_with("/raw/") => (RAW, &url[4..]),
            url if url.starts_with("/gist-raw/") => (GIST_RAW, &url[9..]),
            url => (HOST, url),
        };
        let secure = self.origin.starts_with("https:");
        request.origin.scheme = if secure { Scheme::Https } else { Scheme::Http };
        request.origin.host = host;
        request.origin.port = if secure { 443 } else { 80 };
        request.path_and_query = path;
        request
    }

    fn rewrite(&self, req: Request<'_>, reply: &mut Reply<Bytes>) {
        let origin = &self.origin;
        for (name, raw) in &mut reply.fields {
            let Ok(text) = std::str::from_utf8(raw) else {
                continue;
            };
            match name.as_str() {
                "Set-Cookie" if req.origin.scheme == Scheme::Http => {
                    *raw = text.replace("; Secure", "").into_bytes();
                }
                "Location" | "Link" => {
                    *raw = text
                        .replace("https://api.github.com", &format!("{origin}/api/v3"))
                        .into_bytes();
                }
                _ => (),
            }
        }
        let kind = reply
            .fields
            .iter()
            .find(|(n, _)| n.eq_ignore_ascii_case("Content-Type"))
            .map_or(&[][..], |(_, v)| v.as_slice());
        let bytes = reply.body.bytes();
        if req.origin.host == API
            && kind.starts_with(b"application/json")
            && let Ok(mut value) = serde_json::from_slice(bytes)
        {
            local_urls(&mut value, origin);
            reply.body = Bytes::new(Shared::from(value.to_string().into_bytes()));
        } else if req.origin.host == HOST
            && kind.starts_with(b"text/html")
            && let Ok(html) = std::str::from_utf8(bytes)
        {
            let html = html
                .replace(
                    "readonly value=\"https://github.com/",
                    &format!("readonly value=\"{origin}/"),
                )
                .replace(
                    "<pre>git remote add origin https://github.com/",
                    &format!("<pre>git remote add origin {origin}/"),
                );
            reply.body = Bytes::new(Shared::from(html.into_bytes()));
        }
    }
}

impl Site for Local<'_> {
    type Body = Bytes;
    type Upload = FormBody;

    fn begin(&self, request: Request<'_>) -> Result<FormBody, Reply<Bytes>> {
        self.site.lock().unwrap().begin(self.target(request))
    }

    fn receive(&self, upload: &mut FormBody, data: &[u8]) -> Result<usize, Reply<Bytes>> {
        self.site.lock().unwrap().receive(upload, data)
    }

    fn finish(
        &mut self,
        request: Request<'_>,
        upload: FormBody,
        trailers: &[Field],
        visit: Visit<'_>,
    ) -> Reply<Bytes> {
        let req = self.target(request);
        let mut reply = self
            .site
            .lock()
            .unwrap()
            .finish(req, upload, trailers, visit);
        self.rewrite(req, &mut reply);
        reply
    }
}

fn local_urls(value: &mut serde_json::Value, origin: &str) {
    use serde_json::Value;
    match value {
        Value::Array(items) => {
            for item in items {
                local_urls(item, origin);
            }
        }
        Value::Object(object) => {
            for (key, item) in object {
                if (key == "url" || key.ends_with("_url"))
                    && let Some(s) = item.as_str()
                {
                    *item = Value::String(
                        s.replace("https://api.github.com", &format!("{origin}/api/v3"))
                            .replace("https://gist.github.com", &format!("{origin}/gists"))
                            .replace(
                                "https://gist.githubusercontent.com",
                                &format!("{origin}/gist-raw"),
                            )
                            .replace(
                                "https://raw.githubusercontent.com",
                                &format!("{origin}/raw"),
                            )
                            .replace("https://github.com", origin),
                    );
                } else {
                    local_urls(item, origin);
                }
            }
        }
        _ => {}
    }
}
