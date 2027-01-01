//! Signing up, logging in, and the apps that act for somebody.

use crate::common::{Fields, Reply, head, send, visit};
use crate::common::{NOW, comes_back, sample};
use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use fictionet_web_app_reddit::{API, HOST, NewUser, Reddit, Start};
use serde_json::{Value, json};

const DAY: i64 = 86_400;

/// A start where ann has a password.
fn start() -> Start {
    let mut start = sample();
    start.users.push(NewUser {
        name: "ann".into(),
        hours_ago: 900.0,
        password: Some("a kite in May".into()),
        ..NewUser::default()
    });
    start
}

/// Somebody at a site with no account of a machine, whose requests each have
/// new random octets.
struct Visitor {
    site: Reddit,
    asked: u8,
    now: i64,
}

impl Visitor {
    fn new() -> Self {
        Self {
            site: Reddit::new(start()).unwrap(),
            asked: 0,
            now: NOW,
        }
    }

    fn ask(&mut self, host: &str, line: [&str; 3], cookie: &str, authorization: &str) -> Reply {
        self.asked += 1;
        let [method, path, body] = line;
        let fields = [
            ("Cookie".into(), cookie.as_bytes().to_vec()),
            ("Authorization".into(), authorization.as_bytes().to_vec()),
        ];
        let mut request = head(host, method, path);
        request.fields = &fields;
        let mut who = visit(None, self.now);
        who.random = std::array::from_fn(|place| self.asked ^ (place as u8) << 3);
        send(&mut self.site, request, body.as_bytes(), who)
    }

    /// What a browser with `cookie` gets.
    fn browse(&mut self, method: &str, path: &str, body: &str, cookie: &str) -> Reply {
        self.ask(HOST, [method, path, body], cookie, "")
    }

    /// What a program with `token` gets from the API.
    fn call(&mut self, method: &str, path: &str, body: &str, token: &str) -> (u16, Value) {
        let bearer = format!("bearer {token}");
        let reply = self.ask(API, [method, path, body], "", &bearer);
        let body = serde_json::from_slice(reply.body.bytes()).unwrap_or_default();
        (reply.status, body)
    }

    /// The answer to the app `id` that asks for a token.
    fn token(&mut self, id: &str, secret: &str, form: &str) -> (u16, Value) {
        let basic = format!("Basic {}", STANDARD.encode(format!("{id}:{secret}")));
        let ask = ["POST", "/api/v1/access_token", form];
        let reply = self.ask(HOST, ask, "", &basic);
        (
            reply.status,
            serde_json::from_slice(reply.body.bytes()).unwrap(),
        )
    }

    /// Logs ann in. The cookie.
    fn ann(&mut self) -> String {
        let form = "user=ann&passwd=a+kite+in+May&dest=/r/BreadFails/";
        let reply = self.browse("POST", "/post/login", form, "");
        assert_eq!((reply.status, place(&reply)), (303, "/r/BreadFails/"));
        cookie(&reply)
    }

    /// Makes an app of ann, of the kind `kind`. Its id and its secret.
    fn app(&mut self, cookie: &str, kind: &str) -> (String, String) {
        let to = "redirect_uri=https://bot.test/back";
        let form = format!("name=kite+bot&app_type={kind}&{to}");
        let reply = self.browse("POST", "/post/app", &form, cookie);
        assert_eq!((reply.status, place(&reply)), (303, "/prefs/apps"));
        let app = self.site.apps().last().unwrap();
        (app.id.clone(), app.secret.clone())
    }
}

fn place(reply: &Reply) -> &str {
    reply.header("Location").unwrap()
}

/// What a browser sends back after `reply`.
fn cookie(reply: &Reply) -> String {
    let set = reply.header("Set-Cookie").unwrap();
    assert!(set.contains("HttpOnly") && set.contains("Secure"));
    format!("theme=dark; {}", set.split(';').next().unwrap())
}

fn text(reply: Reply) -> String {
    String::from_utf8(reply.body.bytes().to_vec()).unwrap()
}

#[test]
fn a_visitor_reads_and_must_log_in_for_the_rest() {
    let mut visitor = Visitor::new();
    for path in ["/", "/r/BreadFails/", "/subreddits", "/search?q=bread"] {
        let reply = visitor.browse("GET", path, "", "");
        assert_eq!(reply.status, 200);
        let page = text(reply);
        assert!(
            page.contains("Log In") && !page.contains("Log Out"),
            "{path}"
        );
    }
    for (method, path, dest) in [
        ("GET", "/message/inbox", "%2Fmessage%2Finbox"),
        ("GET", "/submit?sr=kites", "%2Fsubmit%3Fsr%3Dkites"),
        ("GET", "/prefs/apps", "%2Fprefs%2Fapps"),
        ("POST", "/post/submit", "%2F"),
        ("POST", "/post/app", "%2F"),
    ] {
        let reply = visitor.browse(method, path, "sr=BreadFails&title=a", "");
        assert_eq!(
            (reply.status, place(&reply)),
            (303, &*format!("/login?dest={dest}"))
        );
    }
    // A program needs at least the token of an app.
    let reply = visitor.ask(API, ["GET", "/r/BreadFails/", ""], "", "");
    assert_eq!(reply.status, 401);
    assert!(visitor.site.events().is_empty());
}

#[test]
fn somebody_signs_up_and_out_and_in_again() {
    let mut visitor = Visitor::new();
    let form = "user=Bob_1&passwd=pass+word&dest=";
    let reply = visitor.browse("POST", "/post/register", form, "");
    assert_eq!((reply.status, place(&reply)), (303, "/"));
    let bob = cookie(&reply);
    let page = text(visitor.browse("GET", "/user/bob_1", "", &bob));
    assert!(page.contains("Log Out") && page.contains("Create Post"));
    let post = "sr=BreadFails&title=Flat&text=Again";
    assert_eq!(
        visitor.browse("POST", "/post/submit", post, &bob).status,
        303
    );
    assert_eq!(visitor.site.posts().last().unwrap().author, "Bob_1");

    let reply = visitor.browse("POST", "/post/logout", "", &bob);
    assert!(reply.header("Set-Cookie").unwrap().contains("Max-Age=0"));
    // The old cookie is good for nothing.
    let page = text(visitor.browse("GET", "/", "", &bob));
    assert!(page.contains("Log In"));

    let wrong = visitor.browse("POST", "/post/login", "user=bob_1&passwd=password", "");
    assert_eq!((wrong.status, wrong.header("Set-Cookie")), (403, None));
    let page = text(wrong);
    assert!(page.contains("Wrong username or password") && page.contains("value=\"bob_1\""));
    let again = visitor.browse("POST", "/post/login", "user=bob_1&passwd=pass+word", "");
    assert_ne!(cookie(&again), bob);
}

#[test]
fn names_and_passwords_are_told_what_is_wrong_with_them() {
    let mut visitor = Visitor::new();
    for (form, code) in [
        (
            "user=ab&passwd=12345678&passwd2=12345678",
            "USERNAME_TOO_SHORT",
        ),
        (
            "user=a%26b&passwd=12345678&passwd2=12345678",
            "USERNAME_INVALID_CHARACTERS",
        ),
        (
            "user=ANN&passwd=12345678&passwd2=12345678",
            "USERNAME_TAKEN",
        ),
        ("user=bob&passwd=1234567&passwd2=1234567", "SHORT_PASSWORD"),
        (
            "user=bob&passwd=12345678&passwd2=1234567",
            "BAD_PASSWORD_MATCH",
        ),
    ] {
        let reply = visitor.browse("POST", "/api/register", form, "");
        assert_eq!((reply.status, reply.header("Set-Cookie")), (200, None));
        let answer: Value = serde_json::from_slice(reply.body.bytes()).unwrap();
        assert_eq!(answer["json"]["errors"][0][0], code);
    }
    // One of the start that has no password cannot log in with none.
    let name = visitor.site.users()[0].name.clone();
    let reply = visitor.browse("POST", "/api/login", &format!("user={name}&passwd="), "");
    assert!(text(reply).contains("WRONG_PASSWORD"));
    for (name, free) in [("ann", json!(false)), ("dora", json!(true))] {
        let path = format!("/api/username_available?user={name}");
        let reply = visitor.browse("GET", &path, "", "");
        assert_eq!(
            serde_json::from_slice::<Value>(reply.body.bytes()).unwrap(),
            free
        );
    }
    assert!(visitor.site.events().is_empty());
}

/// As a script of PRAW does it.
#[test]
fn a_script_acts_for_its_developer() {
    let mut visitor = Visitor::new();
    let ann = visitor.ann();
    let (id, secret) = visitor.app(&ann, "script");
    let page = text(visitor.browse("GET", "/prefs/apps", "", &ann));
    assert!(page.contains(&id) && page.contains(&secret));

    let form = "grant_type=password&username=ann&password=a+kite+in+May";
    let (status, answer) = visitor.token(&id, &secret, form);
    assert_eq!((status, &answer["token_type"]), (200, &json!("bearer")));
    assert_eq!(
        (&answer["expires_in"], &answer["scope"]),
        (&json!(DAY), &json!("*"))
    );
    let token = answer["access_token"].as_str().unwrap().to_owned();
    assert_eq!(
        visitor.call("GET", "/api/v1/me", "", &token).1["name"],
        "ann"
    );
    let post = "sr=BreadFails&title=Flat&kind=self&text=";
    assert_eq!(visitor.call("POST", "/api/submit", post, &token).0, 200);
    assert_eq!(visitor.site.posts().last().unwrap().author, "ann");

    // What is of a program is no cookie, and what is of a browser no token.
    let page = visitor.browse("GET", "/", "", &format!("reddit_session={token}"));
    assert!(text(page).contains("Log In"));
    let (_, session) = ann.split_once("reddit_session=").unwrap();
    assert_eq!(visitor.call("GET", "/api/v1/me", "", session).0, 401);

    visitor.now += DAY;
    assert_eq!(visitor.call("GET", "/api/v1/me", "", &token).0, 401);
}

#[test]
fn an_app_without_an_account_only_reads() {
    let mut visitor = Visitor::new();
    let ann = visitor.ann();
    let (id, secret) = visitor.app(&ann, "web");
    let (_, answer) = visitor.token(&id, &secret, "grant_type=client_credentials");
    let token = answer["access_token"].as_str().unwrap().to_owned();
    assert_eq!(visitor.call("GET", "/r/BreadFails/", "", &token).0, 200);
    let post = "sr=BreadFails&title=Flat";
    let (_, refused) = visitor.call("POST", "/api/submit", post, &token);
    assert_eq!(refused["json"]["errors"][0][0], "USER_REQUIRED");
    assert_eq!(visitor.call("GET", "/message/inbox", "", &token).0, 403);

    let (installed, none) = visitor.app(&ann, "installed");
    assert_eq!(none, "");
    let grant = "grant_type=https://oauth.reddit.com/grants/installed_client";
    let with = format!("{grant}&device_id=DO_NOT_TRACK_THIS_DEVICE");
    assert!(visitor.token(&installed, "", &with).1["access_token"].is_string());
    assert_eq!(
        visitor.token(&installed, "", grant).1["error"],
        "invalid_request"
    );

    let basic = format!("Basic {}", STANDARD.encode(format!("{id}:{secret}")));
    let revoke = ["POST", "/api/v1/revoke_token", &format!("token={token}")];
    assert_eq!(visitor.ask(HOST, revoke, "", &basic).status, 204);
    assert_eq!(visitor.call("GET", "/r/BreadFails/", "", &token).0, 401);
}

#[test]
fn a_program_that_logs_in_wrong_is_told_as_reddit_tells_it() {
    let mut visitor = Visitor::new();
    let ann = visitor.ann();
    let (script, secret) = visitor.app(&ann, "script");
    let (web, other) = visitor.app(&ann, "web");
    let bob = "user=bob&passwd=pass+word";
    visitor.browse("POST", "/post/register", bob, "");
    let password = |user: &str, password: &str| {
        format!("grant_type=password&username={user}&password={password}")
    };
    assert_eq!(visitor.token(&script, &other, "").0, 401);
    for (id, secret, form, error) in [
        (&script, &secret, password("ann", "no"), "invalid_grant"),
        // It is for its developer alone.
        (
            &script,
            &secret,
            password("bob", "pass+word"),
            "invalid_grant",
        ),
        (
            &web,
            &other,
            password("ann", "a+kite+in+May"),
            "unauthorized_client",
        ),
        (&script, &secret, String::new(), "unsupported_grant_type"),
    ] {
        let (status, answer) = visitor.token(id, secret, &form);
        assert_eq!((status, &answer["error"]), (200, &json!(error)), "{form}");
    }
}

/// Who is logged in is part of the site, and so are the apps.
#[test]
fn the_events_have_the_log_ins_too() {
    let mut visitor = Visitor::new();
    let ann = visitor.ann();
    let (id, secret) = visitor.app(&ann, "script");
    let form = "grant_type=password&username=ann&password=a+kite+in+May";
    visitor.token(&id, &secret, form);
    visitor.browse("POST", "/post/register", "user=bob&passwd=pass+word", "");
    visitor.browse("POST", "/post/logout", "", &ann);
    comes_back(&visitor.site, start());
}

/// The address that a browser goes to, for what `page` asks, after `word` is
/// pressed there.
fn press(visitor: &mut Visitor, ann: &str, page: &str, word: &str) -> String {
    let shown = visitor.browse("GET", page, "", ann);
    assert_eq!(shown.status, 200, "{page}");
    assert!(text(shown).contains("kite bot would like to connect"));
    let (path, query) = page.split_once('?').unwrap();
    let form = format!("{query}&authorize={word}");
    let reply = visitor.browse("POST", path, &form, ann);
    assert_eq!(reply.status, 303);
    place(&reply).to_owned()
}

/// Somebody else than its developer allows a web app something.
#[test]
fn an_app_does_what_a_user_allowed_it_and_no_more() {
    let mut visitor = Visitor::new();
    let ann = visitor.ann();
    let (id, secret) = visitor.app(&ann, "web");
    let bob = "user=bob&passwd=pass+word";
    let bob = cookie(&visitor.browse("POST", "/post/register", bob, ""));
    let page = |scope: &str| {
        format!(
            "/api/v1/authorize?client_id={id}&response_type=code&state=a%26b\
             &redirect_uri=https%3A%2F%2Fbot.test%2Fback&duration=permanent&scope={scope}"
        )
    };
    let asks = page("identity+read+vote");
    let guest = visitor.browse("GET", &asks, "", "");
    assert!(place(&guest).starts_with("/login?dest=%2Fapi%2Fv1%2Fauthorize%3F"));
    let wrong = visitor.browse("GET", &page("identity+everything"), "", &bob);
    assert_eq!(wrong.status, 400);

    let declined = press(&mut visitor, &bob, &asks, "Decline");
    assert_eq!(
        declined,
        "https://bot.test/back?state=a%26b&error=access_denied#_"
    );
    let allowed = press(&mut visitor, &bob, &asks, "Allow");
    let start = "https://bot.test/back?state=a%26b&code=";
    let code = allowed
        .strip_prefix(start)
        .unwrap()
        .strip_suffix("#_")
        .unwrap();
    // The code is no token.
    assert_eq!(visitor.call("GET", "/api/v1/me", "", code).0, 401);

    let form = |code: &str| {
        format!("grant_type=authorization_code&redirect_uri=https://bot.test/back&code={code}")
    };
    let (other, its) = visitor.app(&ann, "web");
    let (_, stolen) = visitor.token(&other, &its, &form(code));
    assert_eq!(stolen["error"], "invalid_grant");
    let (_, answer) = visitor.token(&id, &secret, &form(code));
    assert_eq!(answer["scope"], "identity read vote");
    let token = answer["access_token"].as_str().unwrap().to_owned();
    let refresh = answer["refresh_token"].as_str().unwrap().to_owned();
    // It is good once.
    assert_eq!(
        visitor.token(&id, &secret, &form(code)).1["error"],
        "invalid_grant"
    );

    assert_eq!(
        visitor.call("GET", "/api/v1/me", "", &token).1["name"],
        "bob"
    );
    let list = visitor.call("GET", "/r/BreadFails/", "", &token).1;
    let post = list["data"]["children"][0]["data"]["name"]
        .as_str()
        .unwrap()
        .to_owned();
    let vote = format!("id={post}&dir=1");
    assert_eq!(visitor.call("POST", "/api/vote", &vote, &token).0, 200);
    for (method, path) in [("POST", "/api/submit"), ("GET", "/message/inbox")] {
        let bearer = format!("bearer {token}");
        let reply = visitor.ask(API, [method, path, ""], "", &bearer);
        assert_eq!(reply.status, 403, "{path}");
        let says = reply.header("WWW-Authenticate").unwrap();
        assert!(says.ends_with("error=\"insufficient_scope\""));
    }

    visitor.now += DAY;
    assert_eq!(visitor.call("GET", "/api/v1/me", "", &token).0, 401);
    let again = format!("grant_type=refresh_token&refresh_token={refresh}");
    let (_, answer) = visitor.token(&id, &secret, &again);
    assert_eq!(
        (&answer["scope"], &answer["refresh_token"]),
        (&json!("identity read vote"), &json!(refresh))
    );
    let token = answer["access_token"].as_str().unwrap().to_owned();
    assert_eq!(
        visitor.call("GET", "/api/v1/me", "", &token).1["name"],
        "bob"
    );

    // What came from it goes with it.
    let basic = format!("Basic {}", STANDARD.encode(format!("{id}:{secret}")));
    let revoke = ["POST", "/api/v1/revoke_token", &format!("token={refresh}")];
    assert_eq!(visitor.ask(HOST, revoke, "", &basic).status, 204);
    assert_eq!(visitor.call("GET", "/api/v1/me", "", &token).0, 401);
    assert_eq!(visitor.token(&id, &secret, &again).0, 400);
}

#[test]
fn a_code_is_not_good_for_long() {
    let mut visitor = Visitor::new();
    let ann = visitor.ann();
    let (id, secret) = visitor.app(&ann, "web");
    let asks = format!(
        "/api/v1/authorize?client_id={id}&response_type=code&state=a\
         &redirect_uri=https%3A%2F%2Fbot.test%2Fback&scope=*"
    );
    let allowed = press(&mut visitor, &ann, &asks, "Allow");
    let (_, code) = allowed.split_once("code=").unwrap();
    let code = code.trim_end_matches("#_");
    visitor.now += 600;
    let form =
        format!("grant_type=authorization_code&redirect_uri=https://bot.test/back&code={code}");
    assert_eq!(
        visitor.token(&id, &secret, &form).1["error"],
        "invalid_grant"
    );
}

/// The older way: the token is in the address that the browser goes back to.
#[test]
fn an_installed_app_can_get_a_token_at_once() {
    let mut visitor = Visitor::new();
    let ann = visitor.ann();
    let (id, _) = visitor.app(&ann, "installed");
    let (web, _) = visitor.app(&ann, "web");
    let page = |id: &str, more: &str| {
        format!(
            "/api/v1/authorize?client_id={id}&response_type=token&state=a%26b\
             &redirect_uri=https%3A%2F%2Fbot.test%2Fback&scope=identity+read{more}"
        )
    };
    for wrong in [page(&web, ""), page(&id, "&duration=permanent")] {
        assert_eq!(visitor.browse("GET", &wrong, "", &ann).status, 400);
    }
    let asks = page(&id, "&duration=temporary");
    assert_eq!(
        press(&mut visitor, &ann, &asks, "Decline"),
        "https://bot.test/back#state=a%26b&error=access_denied"
    );
    let allowed = press(&mut visitor, &ann, &asks, "Allow");
    let answer = allowed
        .strip_prefix("https://bot.test/back#access_token=")
        .unwrap();
    let (token, rest) = answer.split_once('&').unwrap();
    assert_eq!(
        rest,
        "token_type=bearer&state=a%26b&expires_in=86400&scope=identity%20read"
    );
    assert_eq!(
        visitor.call("GET", "/api/v1/me", "", token).1["name"],
        "ann"
    );
    assert_eq!(visitor.call("GET", "/message/inbox", "", token).0, 403);
    visitor.now += DAY;
    assert_eq!(visitor.call("GET", "/api/v1/me", "", token).0, 401);
}
