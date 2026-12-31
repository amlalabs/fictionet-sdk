use super::{NOW, body, site};
use fictionet_web_app_paste::{call, tools};
use serde_json::{Value, json};

#[test]
fn each_tool_produces_a_request_on_the_right_host() {
    let mut site = site();
    let mut calls = Vec::new();
    let mut run = |name: &str, args: Value| {
        let call = call(name, &args).unwrap();
        calls.push(name.to_owned());
        let reply = site.answer(&call.request(Some("Ann"), NOW, [calls.len() as u8; 32]));
        assert!((200..400).contains(&reply.status), "{name}");
        reply
    };
    assert!(body(run("public_pastes", json!({}))).contains("Public Pastes"));
    let reply = run("create_folder", json!({"name":"New"}));
    let folder = reply
        .header("Location")
        .unwrap()
        .strip_prefix("/?folder=")
        .unwrap();
    let reply = run(
        "create_paste",
        json!({"text":"  a+b & c  ","visibility":"private","folder":folder}),
    );
    let key = &reply.header("Location").unwrap()[1..];
    assert_eq!(body(run("read_paste", json!({"key":key}))), "  a+b & c  ");
    run(
        "edit_paste",
        json!({"key":key,"text":"new","title":"Next text"}),
    );
    assert!(body(run("user_pastes", json!({"user":"Ann"}))).contains("Next text"));
    run("delete_paste", json!({"key":key}));
    let url = body(run("dpaste", json!({"text":"Now","expiry_days":10})));
    let key = url.strip_prefix("https://dpaste.com/").unwrap();
    assert_eq!(body(run("read_dpaste", json!({"key":key}))), "Now");
    let tools = tools();
    let definitions = tools.as_array().unwrap();
    assert_eq!(definitions.len(), calls.len());
    for item in definitions {
        assert!(
            calls
                .iter()
                .any(|name| name == item["function"]["name"].as_str().unwrap())
        );
    }
}

#[test]
fn tools_do_not_silently_publish_on_bad_arguments() {
    for args in [
        json!({}),
        json!({"text":2}),
        json!({"text":"x","visibility":"prvate"}),
        json!({"text":"x","private":true}),
    ] {
        assert!(call("create_paste", &args).is_err());
    }
    assert!(call("dpaste", &json!({"text":"x","expiry_days":366})).is_err());
    assert!(call("unknown", &json!({})).is_err());
}
