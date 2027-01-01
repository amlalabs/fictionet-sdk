use super::{DAY, NOW, body, get, post, send, site};
use fictionet_web_app_common::Request;
use fictionet_web_app_paste::{HOST, serves};

#[test]
fn the_cookie_controls_the_developer_key_and_logout_revokes_it() {
    let mut site = site();
    let reply = post(
        &mut site,
        "/signup",
        "SignupForm[username]=Beth&SignupForm[password]=abc%2B&SignupForm[email]=b%40example.test",
    );
    assert_eq!(reply.status, 303);
    let cookie = reply.header("set-cookie").unwrap();
    assert!(cookie.contains("; HttpOnly;"));
    let cookie = cookie.split(';').next().unwrap();
    let key = site.user("beth").unwrap().developer_key.clone();
    assert!(!body(get(&mut site, None, "/doc_api")).contains(&key));
    let mut request = Request {
        method: "GET",
        path: "/doc_api",
        time: NOW,
        cookie,
        host: HOST,
        ..Request::default()
    };
    assert!(body(site.answer(&request)).contains(&key));
    request.method = "POST";
    request.path = "/logout";
    assert!(
        site.answer(&request)
            .header("Set-Cookie")
            .unwrap()
            .contains("Max-Age=0")
    );
    request.method = "GET";
    request.path = "/doc_api";
    assert!(!body(site.answer(&request)).contains(&key));
    let bad = post(
        &mut site,
        "/login",
        "LoginForm[username]=Beth&LoginForm[password]=abc",
    );
    assert!(bad.header("Set-Cookie").is_none());
    let good = post(
        &mut site,
        "/login",
        "LoginForm[username]=beth&LoginForm[password]=abc%2B",
    );
    assert_eq!(good.status, 303);
    assert_ne!(
        cookie,
        good.header("Set-Cookie")
            .unwrap()
            .split(';')
            .next()
            .unwrap()
    );
}

#[test]
fn a_folder_is_the_owners_view_of_public_and_hidden_pastes() {
    let mut site = site();
    for (status, title) in [(0, "Listed"), (1, "LinkOnly"), (2, "Personal")] {
        let data = format!(
            "PostForm[text]=body&PostForm[name]={title}&PostForm[status]={status}&PostForm[folder_key]=f1"
        );
        let reply = send(&mut site, NOW, Some("ann"), "POST", "/", &data);
        assert_eq!(reply.status, 303);
        let path = reply.header("Location").unwrap();
        assert_eq!(get(&mut site, Some("Ann"), path).status, 200);
        for prefix in ["", "/raw", "/dl"] {
            let path = format!("{prefix}{path}");
            let status = if status == 2 { 404 } else { 200 };
            assert_eq!(get(&mut site, Some("Max"), &path).status, status);
            assert_eq!(get(&mut site, None, &path).status, status);
        }
        for prefix in ["/edit", "/delete"] {
            let path = format!("{prefix}{path}");
            let reply = send(
                &mut site,
                NOW,
                Some("Max"),
                "POST",
                &path,
                "PostForm[text]=new",
            );
            assert_eq!(reply.status, 403);
        }
    }
    for path in ["/archive", "/u/Ann", "/search?q=body", "/archive/text"] {
        let html = body(get(&mut site, Some("Max"), path));
        assert!(html.contains("Listed"));
        assert!(!html.contains("LinkOnly"));
        assert!(!html.contains("Personal"));
        assert!(!html.contains("Index &amp; notes"));
    }
    let path = "/u/Ann?folder=f1";
    assert_eq!(get(&mut site, None, path).status, 404);
    let html = body(get(&mut site, Some("ann"), path));
    for title in ["Index &amp; notes", "Listed", "LinkOnly", "Personal"] {
        assert!(html.contains(title));
    }
    assert!(!body(get(&mut site, Some("ann"), "/u/Ann")).contains("Personal"));
}

#[test]
fn a_burn_is_atomic_across_page_raw_and_download() {
    let mut site = site();
    for mode in ["", "/raw", "/dl"] {
        let reply = send(
            &mut site,
            NOW,
            Some("Ann"),
            "POST",
            "/",
            "PostForm[text]=last+glance&PostForm[is_burn]=1&PostForm[status]=2",
        );
        let path = reply.header("Location").unwrap();
        let raw = format!("/raw{path}");
        assert_eq!(get(&mut site, None, &raw).status, 404);
        let head = send(&mut site, NOW, Some("Ann"), "HEAD", &raw, "");
        assert_eq!(head.status, 200);
        assert_eq!(head.body, b"");
        let prompt = body(get(&mut site, Some("Ann"), path));
        assert!(prompt.contains("View Paste"));
        assert!(!prompt.contains("last glance"));
        let method = if mode.is_empty() { "POST" } else { "GET" };
        let read = send(
            &mut site,
            NOW,
            Some("Ann"),
            method,
            &format!("{mode}{path}"),
            "",
        );
        assert!(body(read).contains("last glance"));
        for prefix in ["", "/raw", "/dl", "/edit"] {
            assert_eq!(
                get(&mut site, Some("Ann"), &format!("{prefix}{path}")).status,
                404
            );
        }
        let kept = site.paste(&path[1..]).unwrap();
        assert_eq!(kept.burned, Some(NOW));
        assert_eq!(&*kept.draft.text, "last glance");
    }
}

#[test]
fn html_escapes_user_text_but_raw_does_not_and_only_pages_count_hits() {
    let mut site = site();
    let reply = post(
        &mut site,
        "/",
        "PostForm[name]=%22%3Csvg%3E&PostForm[text]=%3C%2Ftextarea%3E%26%0A&PostForm[format]=javascript",
    );
    let path = reply.header("Location").unwrap();
    let raw = format!("/raw{path}");
    assert_eq!(body(get(&mut site, None, &raw)), "</textarea>&\n");
    assert_eq!(site.pastes()[0].hits, 0);
    for user in [None, None, Some("Ann"), Some("ann")] {
        let page = body(get(&mut site, user, path));
        assert!(page.contains("&quot;&lt;svg&gt;"));
        assert!(page.contains("&lt;/textarea&gt;&amp;"));
        assert!(!page.contains("</textarea>&"));
    }
    assert_eq!(site.pastes()[0].hits, 2);
    assert_eq!(
        send(&mut site, NOW + DAY, None, "GET", path, "").status,
        200
    );
    assert_eq!(site.pastes()[0].hits, 3);
}

#[test]
fn paths_are_scoped_to_the_host_and_query_strings_do_not_change_keys() {
    let mut site = site();
    assert!(serves("WWW.PASTEBIN.COM:443"));
    assert!(!serves("examplepastebin.com"));
    let req = Request {
        host: "examplepastebin.com",
        method: "POST",
        path: "/",
        body: b"PostForm[text]=abc",
        ..Request::default()
    };
    assert_eq!(site.answer(&req).status, 404);
    assert_eq!(site.pastes(), []);
    let reply = post(&mut site, "/", "PostForm[text]=abc");
    let path = format!("/raw{}?download=true", reply.header("Location").unwrap());
    assert_eq!(body(get(&mut site, None, &path)), "abc");
}

#[test]
fn an_account_from_the_caller_can_create_a_private_paste_on_an_empty_site() {
    let mut site = fictionet_web_app_paste::Pastes::default();
    let data = "PostForm[text]=draft&PostForm[status]=2";
    let reply = send(&mut site, NOW, Some("Mia"), "POST", "/", data);
    assert_eq!(reply.status, 303);
    let path = reply.header("Location").unwrap();
    assert_eq!(get(&mut site, None, path).status, 404);
    assert_eq!(get(&mut site, Some("mia"), path).status, 200);
    assert_eq!(site.pastes()[0].author.as_deref(), Some("Mia"));
    assert_eq!(site.events()[0].user.as_deref(), Some("Mia"));
    assert!(site.user("mia").unwrap().password.is_none());
}

#[test]
fn a_new_folder_preserves_the_draft_and_selects_the_folder() {
    let mut site = site();
    let draft = "PostForm[text]=%0A%3Cem%3E&PostForm[format]=cpp&PostForm[name]=Paper&name=Folder";
    let page = body(send(&mut site, NOW, Some("Ann"), "POST", "/folder", draft));
    assert!(page.contains("value=\"00000000\" selected>Folder"));
    assert!(page.contains("value=\"cpp\" selected>C++"));
    assert!(page.contains("value=\"Paper\""));
    assert!(page.contains("\n\n&lt;em&gt;</textarea>"));
    assert_eq!(site.pastes(), []);
}

#[test]
fn a_second_browser_login_displaces_a_free_session_but_pro_can_keep_both() {
    let mut site = site();
    for (name, password, pro) in [("Ann", "++the+key++", false), ("Max", "two", true)] {
        let data = format!("LoginForm[username]={name}&LoginForm[password]={password}");
        let reply = post(&mut site, "/login", &data);
        let cookie = reply
            .header("Set-Cookie")
            .unwrap()
            .split(';')
            .next()
            .unwrap();
        assert_eq!(post(&mut site, "/login", &data).status, 303);
        let account = site.user(name).unwrap().developer_key.clone();
        let page = body(site.answer(&Request {
            host: HOST,
            path: "/doc_api",
            method: "GET",
            cookie,
            time: NOW,
            ..Request::default()
        }));
        assert_eq!(page.contains(&format!("<code>{account}</code>")), pro);
    }
}

#[test]
fn crlf_comments_and_quotes_do_not_split_inside_highlight_spans() {
    let mut site = site();
    let cases = [
        ("rust", "// first\r\nfn f() {}\r\n// second\r\n"),
        ("python", "# first\r\nx = 1\r\n"),
        ("html5", "\"><img src=x onerror=\"a\">\r\nnext\r\n"),
    ];
    for (format, text) in cases {
        let data = format!(
            "PostForm[format]={format}&PostForm[text]={}",
            fictionet_web_app_common::encode(text)
        );
        let reply = post(&mut site, "/", &data);
        assert_eq!(reply.status, 303);
        let path = reply.header("Location").unwrap();
        let html = body(get(&mut site, None, path));
        assert!(
            !html.contains("\r</span>"),
            "carriage return inside highlight span for {format}: {html}"
        );
    }
}

#[test]
fn logging_out_with_a_displaced_session_clears_the_cookie_and_redirects() {
    let mut site = site();
    let creds = "LoginForm[username]=Ann&LoginForm[password]=++the+key++";
    let first = post(&mut site, "/login", creds);
    let stale_cookie = first
        .header("Set-Cookie")
        .unwrap()
        .split(';')
        .next()
        .unwrap()
        .to_owned();
    assert_eq!(post(&mut site, "/login", creds).status, 303);
    let reply = site.answer(&Request {
        host: HOST,
        method: "POST",
        path: "/logout",
        cookie: &stale_cookie,
        time: NOW,
        ..Request::default()
    });
    assert_eq!(reply.status, 303);
    assert_eq!(reply.header("Location"), Some("/"));
    assert!(reply.header("Set-Cookie").unwrap().contains("Max-Age=0"));
}

#[test]
fn an_empty_folder_name_preserves_the_draft_with_a_plain_error() {
    let mut site = site();
    let draft = "PostForm[text]=keep+me&PostForm[name]=Draft&name=+++";
    let reply = send(&mut site, NOW, Some("Ann"), "POST", "/folder", draft);
    assert_eq!(reply.status, 400);
    let page = body(reply);
    assert!(page.contains("keep me"));
    assert!(page.contains(r#"value="Draft""#));
    assert!(page.contains(r#"role="alert""#));
    assert!(!page.contains("api_folder_key"));
}

#[test]
fn search_is_linked_in_the_footer_and_has_a_form_on_the_search_page() {
    let mut site = site();
    let home = body(get(&mut site, None, "/"));
    let footer = home.split("<footer>").nth(1).unwrap();
    assert!(footer.contains(r#"<a href="/search">search</a>"#));
    let search = body(get(&mut site, None, "/search?q=hello"));
    let main = search
        .split("<main>")
        .nth(1)
        .unwrap()
        .split("</main>")
        .next()
        .unwrap();
    assert!(main.contains(r#"action="/search""#));
    assert!(main.contains(r#"<label for="search-q">"#));
    assert!(main.contains(r#"value="hello""#));
}

#[test]
fn pages_declare_an_inline_icon_on_both_hosts() {
    let mut site = site();
    let pastebin = body(get(&mut site, None, "/"));
    assert!(pastebin.contains(r#"<link rel="icon" href="data:"#));
    let dpaste = body(site.answer(&Request {
        host: fictionet_web_app_paste::DPASTE,
        method: "GET",
        path: "/",
        time: NOW,
        ..Request::default()
    }));
    assert!(dpaste.contains(r#"<link rel="icon" href="data:"#));
}

#[test]
fn favicon_requests_do_not_return_404_on_either_host() {
    let mut site = site();
    for host in [HOST, fictionet_web_app_paste::DPASTE] {
        let reply = site.answer(&Request {
            host,
            method: "GET",
            path: "/favicon.ico",
            time: NOW,
            ..Request::default()
        });
        assert_eq!(reply.status, 204);
    }
}
