use super::*;

pub fn swagger() -> String {
    r#"<!DOCTYPE html>
<html><head>
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<link type="text/css" rel="stylesheet" href="/swagger/swagger-ui.css">
<link rel="shortcut icon" href="/swagger/favicon.png">
<title>LiteLLM API - Swagger UI</title>
</head><body><div id="swagger-ui"></div>
<script src="/swagger/swagger-ui-bundle.js"></script>
<script>
const ui = SwaggerUIBundle({url:'/openapi.json',dom_id:'#swagger-ui',layout:'BaseLayout',
 deepLinking:true,showExtensions:true,showCommonExtensions:true,
 oauth2RedirectUrl:window.location.origin+'/docs/oauth2-redirect',
 presets:[SwaggerUIBundle.presets.apis,SwaggerUIBundle.SwaggerUIStandalonePreset]});
</script></body></html>"#
        .into()
}

pub fn login() -> String {
    r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>LiteLLM Dashboard</title>
<style>body{font:14px system-ui;color:#18181b;background:#fafafa;display:grid;min-height:95vh;place-items:center}main{width:340px;background:white;padding:32px;border:1px solid #e4e4e7;border-radius:8px}label{display:block;margin-top:20px}input,button{box-sizing:border-box;width:100%;padding:10px;margin-top:8px;border:1px solid #d4d4d8;border-radius:6px}button{background:#18181b;color:white;margin-top:24px;cursor:pointer}p{color:#71717a}</style>
</head><body><main><h1>LiteLLM</h1><h2>Sign in</h2><p>Sign in to your LiteLLM dashboard</p>
<form method="post" action="/login"><label for="username">Username</label>
<input id="username" name="username" autocomplete="username" required>
<label for="password">Password</label><input id="password" name="password" type="password" autocomplete="current-password" required>
<button type="submit">Sign in</button></form></main></body></html>"#.into()
}

pub fn asset(path: &str) -> Option<Answer> {
    let (bytes, content_type): (&[u8], _) = match path {
        "/swagger/swagger-ui-bundle.js" => (
            include_bytes!("../../../assets/swagger/swagger-ui-bundle.js"),
            "text/javascript; charset=utf-8",
        ),
        "/swagger/swagger-ui.css" => (
            include_bytes!("../../../assets/swagger/swagger-ui.css"),
            "text/css; charset=utf-8",
        ),
        "/swagger/favicon.png" => (
            include_bytes!("../../../assets/swagger/favicon.png"),
            "image/png",
        ),
        _ => return None,
    };
    let mut answer = Answer::new(Payload::Static(bytes));
    answer.content_type = Some(content_type);
    Some(answer)
}
