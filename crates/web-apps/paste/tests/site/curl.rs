//! Run curl against the example's HTTP adapter on ephemeral loopback ports.

use std::io::Write;
use std::net::TcpListener;
use std::process::{Command, Stdio};
use std::sync::Mutex;

use fictionet_web_app_paste::{DPASTE, HOST, Pastes};

#[path = "../../../common/tests/support/loopback.rs"]
mod loopback;

#[path = "../../examples/serve/http.rs"]
mod http;

fn curl(site: &Mutex<Pastes>, host: &str, path: &str, args: &[&str], stdin: &str) -> String {
    let server = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let url = format!("http://{}{path}", server.local_addr().unwrap());
    let mut cmd = Command::new("curl");
    cmd.args([
        "--disable",
        "--noproxy",
        "*",
        "--fail-with-body",
        "--silent",
        "--show-error",
    ])
    .arg("-H")
    .arg(format!("Host: {host}"))
    .args(args)
    .arg(url)
    .stdin(Stdio::piped())
    .stdout(Stdio::piped());
    let mut process = cmd.spawn().unwrap();
    process
        .stdin
        .take()
        .unwrap()
        .write_all(stdin.as_bytes())
        .unwrap();
    let (stream, _) = server.accept().unwrap();
    http::serve(site, stream).unwrap();
    let result = process.wait_with_output().unwrap();
    let body = String::from_utf8(result.stdout).unwrap();
    assert!(result.status.success(), "{body}");
    body
}

#[test]
#[ignore = "needs an unprivileged network namespace"]
fn curl_posts_lists_reads_and_removes_a_paste() {
    loopback::run(posts_lists_reads_and_removes_a_paste);
}

fn posts_lists_reads_and_removes_a_paste() {
    let site = Mutex::new(super::site());
    let api = "/api/api_post.php";
    let post = |path: &str, args: &[&str]| {
        let mut fields = vec!["-X", "POST", "-d", "api_dev_key=app"];
        fields.extend_from_slice(args);
        curl(&site, HOST, path, &fields, "")
    };
    let url = post(
        api,
        &["-d", "api_paste_code=test", "-d", "api_option=paste"],
    );
    let key = url.strip_prefix("https://pastebin.com/").unwrap();
    assert_eq!(curl(&site, HOST, &format!("/raw/{key}"), &[], ""), "test");
    let token = post(
        "/api/api_login.php",
        &["-d", "api_user_name=Max", "-d", "api_user_password=two"],
    );
    let auth = format!("api_user_key={token}");
    let url = post(
        api,
        &[
            "-d",
            &auth,
            "-d",
            "api_option=paste",
            "-d",
            "api_paste_private=2",
            "--data-urlencode",
            "api_paste_code=one + two",
        ],
    );
    let key = url.strip_prefix("https://pastebin.com/").unwrap();
    let id = format!("api_paste_key={key}");
    let list = post(
        api,
        &[
            "-d",
            &auth,
            "-d",
            "api_option=list",
            "-d",
            "api_results_limit=100",
        ],
    );
    assert!(list.contains(&format!("<paste_key>{key}</paste_key>")));
    let user = post(api, &["-d", &auth, "-d", "api_option=userdetails"]);
    assert!(user.contains("<user_name>Max</user_name>"));
    for path in ["/api/api_raw.php", api] {
        assert_eq!(
            post(
                path,
                &["-d", &auth, "-d", "api_option=show_paste", "-d", &id]
            ),
            "one + two"
        );
    }
    assert_eq!(
        post(api, &["-d", &auth, "-d", "api_option=delete", "-d", &id]),
        "Paste Removed"
    );
    assert_eq!(
        post(api, &["-d", &auth, "-d", "api_option=list"]),
        "No pastes found."
    );
}

#[test]
#[ignore = "needs an unprivileged network namespace"]
fn curl_sends_stdin_in_a_multipart_field_and_can_delete_an_owned_item() {
    loopback::run(sends_stdin_in_a_multipart_field_and_can_delete_an_owned_item);
}

fn sends_stdin_in_a_multipart_field_and_can_delete_an_owned_item() {
    let site = Mutex::new(super::site());
    let text = "  if (a && b) {\n    return '中';\n  }\n";
    let path = "/api/v2/";
    let args = [
        "-F",
        "content=<-",
        "-F",
        "syntax=js",
        "-F",
        "expiry_days=10",
    ];
    let url = curl(&site, DPASTE, path, &args, text);
    let key = url.strip_prefix("https://dpaste.com/").unwrap();
    assert_eq!(curl(&site, DPASTE, &format!("/{key}.txt"), &[], ""), text);
    let auth = "Authorization: Bearer one";
    let url = curl(&site, DPASTE, path, &["-H", auth, "-F", "content=<-"], text);
    let key = url.strip_prefix("https://dpaste.com/").unwrap();
    let path = format!("/api/v2/delete/{key}");
    assert_eq!(
        curl(
            &site,
            DPASTE,
            &path,
            &["-H", auth, "-X", "DELETE", "-w", "%{http_code}"],
            ""
        ),
        "204"
    );
}
