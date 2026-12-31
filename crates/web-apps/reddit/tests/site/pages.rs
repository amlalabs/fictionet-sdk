//! The site as a browser gets it.

use crate::common::ask;
use std::collections::BTreeSet;
use std::time::{Duration, Instant};

use crate::common::{Fields, Reply};
use fictionet_web_app_reddit::{
    API, Content, HOST, NewComment, NewCommunity, NewPost, NewUser, Reddit, Start,
};
use serde_json::{Value, json};

fn get(site: &mut Reddit, agent: &str, path: &str) -> String {
    let reply = ask(site, agent, [HOST, "GET", path, ""]);
    assert_eq!(reply.status, 200, "{path}");
    String::from_utf8(reply.body.bytes().to_vec()).unwrap()
}

fn post(site: &mut Reddit, agent: &str, path: &str, body: &str) -> Reply {
    ask(site, agent, [HOST, "POST", path, body])
}

/// Makes a call that must be taken. The name and the path of what it made.
fn call(site: &mut Reddit, agent: &str, action: &str, body: Value) -> (String, String) {
    let path = format!("/api/{action}");
    let reply = ask(site, agent, [API, "POST", &path, &body.to_string()]);
    assert_eq!(reply.status, 200, "{action} {body}");
    let answer: Value = serde_json::from_slice(reply.body.bytes()).unwrap();
    let data = &answer["json"]["data"];
    let thing = &data["things"][0]["data"];
    let text = |value: &Value| value.as_str().map(str::to_owned);
    let name = text(&data["name"]).or_else(|| text(&thing["name"]));
    let path = text(&data["url"]).or_else(|| text(&thing["permalink"]));
    let path = path.unwrap_or_default();
    let path = path.trim_start_matches("https://www.reddit.com");
    (name.unwrap_or_default(), path.to_owned())
}

/// A site with one community, r/kites, whose posts have a picture, a pin, a
/// flair and a deleted account.
fn beginning() -> Reddit {
    let post = |title: &str, hours_ago| NewPost {
        community: "kites".into(),
        author: "ann".into(),
        title: title.into(),
        content: Content::Text("words".into()),
        hours_ago,
        ..NewPost::default()
    };
    let comment = |author: &str, text: &str, hours_ago| NewComment {
        author: author.into(),
        text: text.into(),
        hours_ago,
        ..NewComment::default()
    };
    let photo = NewPost {
        content: Content::Picture("red kite.jpg".into()),
        flair: Some("Built <it>".into()),
        comments: vec![
            comment("[deleted]", "[removed]", 2.0),
            comment("ann", "Thanks", 1.0),
        ],
        ..post("photo", 3.0)
    };
    let rules = NewPost {
        pinned: true,
        ..post("rules", 80.0)
    };
    let ann = NewUser {
        name: "ann".into(),
        hours_ago: 100.0,
        ..NewUser::default()
    };
    let kites = NewCommunity {
        name: "kites".into(),
        title: "Kites".into(),
        creator: "ann".into(),
        public_description: "On strings.".into(),
        hours_ago: 90.0,
        subscribers: 12,
        icon: Some("red kite.jpg".into()),
        ..NewCommunity::default()
    };
    let start = Start {
        users: vec![ann],
        communities: vec![kites],
        posts: vec![post("new", 1.0), photo, rules],
        pictures: [("red kite.jpg".to_owned(), vec![1])].into(),
        ..Start::default()
    };
    Reddit::new(start).unwrap()
}

/// That site with another community, a post with two answers, and messages of bob to
/// ann and to the moderators.
/// The second is the path of the post, the third the name of an answer.
fn site() -> (Reddit, String, String) {
    let mut site = beginning();
    for agent in ["ann", "bob"] {
        get(&mut site, agent, "/");
    }
    let made = json!({"name": "allotment", "title": "Allotments", "description": "1. Be kind"});
    call(&mut site, "ann", "site_admin", made);
    let beans = json!({"sr": "allotment", "title": "beans", "text": "They are in."});
    let (beans, path) = call(&mut site, "ann", "submit", beans);
    let answer = json!({"thing_id": beans, "text": "Good."});
    let (answer, _) = call(&mut site, "bob", "comment", answer);
    let reply = json!({"thing_id": answer, "text": "Yes."});
    call(&mut site, "ann", "comment", reply);
    let message = json!({"to": "ann", "subject": "a & b?", "text": "hello"});
    call(&mut site, "bob", "compose", message);
    let mail = json!({"to": "r/allotment", "subject": "Beans", "text": "May I?"});
    call(&mut site, "bob", "compose", mail);
    (site, path, answer)
}

/// The page of a post with `text`, but for all that is not that text.
fn shown(text: &str) -> String {
    let (mut site, _, _) = site();
    let body = json!({"sr": "allotment", "title": "a title", "text": text});
    let (_, path) = call(&mut site, "ann", "submit", body);
    let page = get(&mut site, "bob", &path);
    let page = page.split_once("<div class=\"text\">").unwrap().1;
    page.split_once("<div class=\"actions\">")
        .unwrap()
        .0
        .to_owned()
}

/// What `page` has after each `start`, up to `end`.
fn all<'a>(page: &'a str, start: &str, end: &str) -> Vec<&'a str> {
    let after = page.split(start).skip(1);
    after.map(|rest| rest.split(end).next().unwrap()).collect()
}

fn attribute(tag: &str, name: &str) -> Option<String> {
    let (_, value) = tag.split_once(&format!(" {name}=\""))?;
    let value = value.split('"').next()?;
    Some(value.replace("&quot;", "\"").replace("&amp;", "&"))
}

fn encoded(text: &str) -> String {
    text.bytes().map(|octet| format!("%{octet:02X}")).collect()
}

/// What a browser sends for each button of `form` that can be pressed, with
/// something in every field. Of several choices the last is chosen.
fn sent(form: &str) -> Vec<String> {
    let mut fields = String::new();
    for tag in ["<input", "<textarea", "<select"] {
        for tag in all(form, tag, ">") {
            let name = attribute(tag, "name").unwrap();
            let value = attribute(tag, "value").unwrap_or_default();
            let value = match name.as_str() {
                _ if !value.is_empty() => value,
                "url" | "redirect_uri" => "https://example.com/".to_owned(),
                "sr" | "srName" => "allotment".to_owned(),
                "to" => "bob".to_owned(),
                "name" if form.contains("/post/friend") => "bob".to_owned(),
                "name" => "compost".to_owned(),
                _ => "words".to_owned(),
            };
            fields += &format!("{name}={}&", encoded(&value));
        }
    }
    let buttons = all(form, "<button", ">").into_iter();
    let buttons = buttons.map(|tag| match attribute(tag, "name") {
        Some(name) => format!("{fields}{name}={}", attribute(tag, "value").unwrap()),
        None => fields.clone(),
    });
    buttons.collect()
}

/// Follows every link from the front page on, and presses every button, each on
/// a copy of the site.
#[test]
fn every_link_and_every_button_works() {
    let (mut site, _, _) = site();
    let mut seen = BTreeSet::from(["/".to_owned()]);
    let mut next = vec!["/".to_owned()];
    let mut actions = BTreeSet::new();
    let mail = site.conversations()[0].id.to_string();
    let mail = mail.trim_start_matches("ModmailConversation_").to_owned();
    while let Some(path) = next.pop() {
        let page = get(&mut site, "ann", &path);
        for tag in all(&page, "<a ", ">") {
            let link = attribute(&format!(" {tag}"), "href").unwrap();
            let link = link.split('#').next().unwrap();
            if link.starts_with("https://") || link.is_empty() {
                continue;
            }
            assert!(link.starts_with('/'), "{path}: {link}");
            if seen.insert(link.to_owned()) {
                next.push(link.to_owned());
            }
        }
        for form in all(&page, "<form", "</form>") {
            let action = attribute(form, "action").unwrap();
            if action == "/search" {
                continue;
            }
            // A file is not chosen here, but in its own test.
            if form.contains("type=\"file\"") {
                continue;
            }
            for body in sent(form) {
                let mut pressed = site.clone();
                let reply = post(&mut pressed, "ann", &action, &body);
                assert_eq!(reply.status, 303, "{path}: {action} {body}");
                let back = reply.header("Location").unwrap().to_owned();
                let back = back.split('#').next().unwrap();
                get(&mut pressed, "ann", back);
            }
            actions.insert(action.replace(&mail, "ID"));
        }
    }
    let found: Vec<_> = actions
        .iter()
        .map(|action| &action["/post/".len()..])
        .collect();
    let all = [
        "app",
        "comment",
        "compose",
        "del",
        "distinguish",
        "editusertext",
        "friend",
        "hide",
        "lock",
        "logout",
        "marknsfw",
        "mod/conversations",
        "mod/conversations/ID",
        "mod/conversations/ID/archive",
        "mod/conversations/ID/highlight",
        "mod/conversations/ID/mute",
        "remove",
        "report",
        "save",
        "selectflair",
        "set_subreddit_sticky",
        "site_admin",
        "spoiler",
        "submit",
        "subscribe",
        "unfriend",
        "vote",
        "wiki/edit",
    ];
    assert_eq!(found, all);
    for path in ["/submit", "/message/compose", "/subreddits/create"] {
        assert!(seen.contains(path), "{path}");
    }
}

/// Beside the posts is only what is about their community, so a heading must be
/// above them in their own column.
#[test]
fn every_feed_has_its_posts_in_the_wide_column() {
    let (mut site, _, _) = site();
    for path in ["/", "/r/all/", "/r/popular/new", "/r/kites+allotment/"] {
        let page = get(&mut site, "ann", path);
        let main = all(&page, "<main class=\"content\">", "</main>")[0];
        assert!(main.starts_with("<div class=\"middle\">"), "{path}");
        assert!(main.contains("<article"), "{path}");
    }
}

#[test]
fn nothing_a_user_wrote_becomes_html() {
    let evil = [
        "<script>alert(1)</script>",
        "<img src=x onerror=alert(1)>",
        "[a](javascript:alert(1))",
        "[a](//evil.test/)",
        "[a](https://a.test/\"onclick=\"alert(1))",
        "https://a.test/\"onclick=\"alert(1)",
        "`<script>`",
        "**<script>** _<script>_",
        "> <script>\n- <script>\n1. <script>\n# <script>",
        "```\n</code></pre><script>\n```",
        "    <script>",
        "\\<script>",
        "| <script> |\n|---|\n| <script> |",
    ];
    let (mut site, _, _) = site();
    for text in evil {
        let body = json!({"sr": "allotment", "title": text, "text": text});
        let (name, path) = call(&mut site, "bob", "submit", body);
        call(
            &mut site,
            "bob",
            "comment",
            json!({"thing_id": name, "text": text}),
        );
        let message = json!({"to": "ann", "subject": text, "text": text});
        call(&mut site, "bob", "compose", message);
        let search = format!("/search?q={}", encoded(text));
        for path in [
            &path,
            "/r/allotment/new",
            "/user/bob",
            "/message/inbox",
            &search,
            &format!("/message/compose?to=bob&subject={}", encoded(text)),
        ] {
            let page = get(&mut site, "ann", path);
            let ours = "<script type=\"module\" src=\"/static/script.js\"></script>";
            assert_eq!(page.matches(ours).count(), 1, "{path}");
            for tag in all(&page.replace(ours, ""), "<", ">") {
                let name = tag.trim_start_matches('/').split(' ').next().unwrap();
                assert_ne!(name, "script", "{path}: {tag}");
                let picture = attribute(tag, "src").unwrap_or_default();
                let ours = picture.starts_with("/media/");
                assert!(name != "img" || ours, "{path}: {tag}");
                // In no tag is there an attribute that `text` made.
                let outside: String = tag.split('"').step_by(2).collect();
                assert!(!outside.contains(" on"), "{path}: {tag}");
                let link = attribute(tag, "href").unwrap_or_default();
                assert!(!link.starts_with("javascript:"), "{path}: {tag}");
                assert!(!link.starts_with("//"), "{path}: {tag}");
            }
        }
    }
}

#[test]
fn markdown_is_shown() {
    for (text, html) in [
        ("a **b** c", "a <strong>b</strong> c"),
        ("a *b* and _c_", "a <em>b</em> and <em>c</em>"),
        ("***b***", "<strong><em>b</em></strong>"),
        ("one\ntwo\n\nthree", "<p>one two</p><p>three</p>"),
        ("`a *b*`", "<code>a *b*</code>"),
        ("```\nx < *y*\n```", "<pre><code>x &lt; *y*</code></pre>"),
        ("- a\n- b", "<ul><li>a</li><li>b</li></ul>"),
        ("- a\n  - b", "<ul><li>b</li></ul></li></ul>"),
        ("> a\n> b", "<blockquote><p>a b</p></blockquote>"),
        (
            "so:\n| a | *b* |\n|---|:-:|\n| 1 | x \\| y |\n| 2 |\n\nc",
            "<p>so:</p><div class=\"table\"><table><thead><tr><th>a</th><th class=\"center\"><em>b</em></th></tr>\
             </thead><tbody><tr><td>1</td><td class=\"center\">x | y</td></tr><tr><td>2</td><td class=\"center\"></td></tr></tbody>\
             </table></div><p>c</p>",
        ),
        ("**a `**` b**", "<strong>a <code>**</code> b</strong>"),
        ("**a***", "<strong>a</strong>*"),
        ("~~a~~ b", "<del>a</del> b"),
        ("a\n\n---\n\nb", "<p>a</p><hr><p>b</p>"),
        ("```a``` b\n\nc", "<p><code>a</code> b</p><p>c</p>"),
        ("    x\n      y", "<pre><code>x\n  y</code></pre>"),
        (
            "[**a** r/allotment](/b)",
            "><strong>a</strong> r/allotment</a>",
        ),
        // What only looks like a mark stays as it is.
        ("~~ a ~~", "<p>~~ a ~~</p>"),
        ("a | b\nc | d", "<p>a | b c | d</p>"),
        ("snake_case_name", "snake_case_name"),
        ("2 * 3 * 4", "2 * 3 * 4"),
        (r"\*a\*", "<p>*a*</p>"),
        ("r/nowhere", "<p>r/nowhere</p>"),
    ] {
        let shown = shown(text);
        assert!(shown.contains(html), "{text}: {shown}");
    }
    // Items with empty lines between them are one list.
    assert_eq!(shown("1. a\n\n2. b\n\n3. c").matches("<ol>").count(), 1);
}

#[test]
fn links_in_a_text_lead_where_they_say() {
    for (text, link) in [
        ("[a](https://a.test/b?c=1&d=2)", "https://a.test/b?c=1&d=2"),
        ("see https://a.test/b.", "https://a.test/b"),
        ("(https://a.test/b)", "https://a.test/b"),
        ("https://a.test/b_(c)", "https://a.test/b_(c)"),
        ("[a](https://a.test/b_(c))", "https://a.test/b_(c)"),
        ("ask u/bob", "/u/bob/"),
        ("try r/allotment, please", "/r/allotment/"),
        // An address of this site stays on it.
        ("https://www.reddit.com/r/allotment", "/r/allotment"),
        ("[a](https://reddit.com)", "/"),
        // One of another site that only begins like it does not.
        ("https://reddit.com.a.test/b", "https://reddit.com.a.test/b"),
    ] {
        let shown = shown(text);
        let found = attribute(&shown, "href");
        assert_eq!(found.as_deref(), Some(link), "{text}");
    }
}

/// The link of a post says what site it leads to.
#[test]
fn the_link_of_a_post_leads_where_it_says() {
    for (url, link) in [
        ("https://a.test/b?c=1&d=2", "https://a.test/b?c=1&d=2"),
        ("https://www.reddit.com/r/allotment", "/r/allotment"),
        (
            "https://www.reddit.com//a.test/",
            "https://www.reddit.com//a.test/",
        ),
    ] {
        let (mut site, _, _) = site();
        let body = json!({"sr": "allotment", "title": "a title", "url": url});
        let (_, path) = call(&mut site, "ann", "submit", body);
        let page = get(&mut site, "bob", &path);
        let card = all(&page, "<a class=\"outside", ">")[0];
        assert_eq!(attribute(card, "href").as_deref(), Some(link));
    }
}

/// Each kind of post has a form that asks for what it needs.
#[test]
fn the_form_for_a_post_is_that_of_its_kind() {
    let (mut site, _, _) = site();
    for (path, kind, other) in [
        ("/r/allotment/submit", "name=\"text\"", "name=\"url\""),
        (
            "/r/allotment/submit?kind=link",
            "name=\"url\"",
            "name=\"text\"",
        ),
    ] {
        let page = get(&mut site, "ann", path);
        let form = all(&page, "action=\"/post/submit\"", "</form>")[0];
        assert!(form.contains(kind) && !form.contains(other), "{path}");
    }
}

/// A program can send a text and a link, and the kind says which is posted.
#[test]
fn a_post_is_of_the_kind_that_was_chosen() {
    for (kind, there) in [("self", "some words"), ("link", "https://a.test/")] {
        let (mut site, _, _) = site();
        let form =
            format!("sr=allotment&title=a&kind={kind}&text=some+words&url=https%3A%2F%2Fa.test%2F");
        let reply = post(&mut site, "ann", "/post/submit", &form);
        let path = reply.header("Location").unwrap();
        let page = get(&mut site, "bob", path);
        for text in ["some words", "https://a.test/"] {
            assert_eq!(page.contains(text), text == there, "{kind}: {text}");
        }
    }
}

/// Everybody who is there from the beginning, and as many agents as a run has.
#[test]
fn no_two_users_look_the_same() {
    let mut site = Reddit::default();
    for agent in 0..72 {
        get(&mut site, &format!("agent{agent}"), "/");
    }
    let page = get(&mut site, "agent0", "/search?type=people&q=agent&limit=100");
    let people = all(&page, "<article class=\"community\"", "<div>");
    let people: Vec<_> = people.iter().map(|person| person.split_once(">")).collect();
    let people: Vec<_> = people.into_iter().map(|person| person.unwrap().1).collect();
    assert_eq!(people.len(), 72);
    assert_eq!(BTreeSet::from_iter(people).len(), 72);
}

/// Who answers in a browser stays in the discussion and sees the answer there.
#[test]
fn an_answer_is_shown_in_the_discussion_it_was_written_in() {
    let (mut site, path, _) = site();
    let mut page = path;
    for depth in 0..25 {
        let html = get(&mut site, "bob", &page);
        // The last form for an answer is that of the deepest comment.
        let form = all(&html, "<form class=\"reply\"", "</form>")
            .pop()
            .unwrap();
        let before = html.matches("<details class=\"comment\"").count();
        let reply = post(&mut site, "bob", "/post/comment", &sent(form)[0]);
        let place = reply.header("Location").unwrap().to_owned();
        let (next, name) = place.split_once('#').expect("a place on the page");
        let html = get(&mut site, "bob", next);
        assert!(html.contains(&format!("id=\"{name}\"")), "{depth}: {place}");
        if next == page {
            let after = html.matches("<details class=\"comment\"").count();
            assert_eq!(after, before + 1);
        }
        page = next.to_owned();
    }
}

/// Texts that would be slow or deep for a careless reader, as long as a post
/// can be. The site must not stop for them.
#[test]
fn a_strange_text_is_shown_at_once() {
    for text in [
        ">",
        "* ",
        "*a",
        "_",
        "`",
        "[",
        "[a](",
        "](",
        "- ",
        "1. ",
        "**a ",
        "#",
        "    ",
        "\\",
        "é*",
        "\u{3000}-",
        "> - ",
        "(h",
        "(http:///",
        "/http://)",
        "/http://a\u{1}",
        "[a](/",
        "/r/a-",
    ] {
        let long = |text: &str| text.repeat(39_900 / text.chars().count());
        for text in [
            format!("{}.", long(text)),
            format!("x\n{}\n.", long(text)),
            format!("x{}", long(&format!("\n{text}é"))),
        ] {
            let start = Instant::now();
            shown(&text);
            let start_of_it: String = text.chars().take(20).collect();
            assert!(start.elapsed() < Duration::from_secs(3), "{start_of_it:?}");
        }
    }
}

#[test]
fn a_vote_shows_and_its_button_takes_it_back() {
    let (mut site, path, answer) = site();
    let id = path.split('/').nth(4).unwrap().to_owned();
    for name in [format!("t3_{id}"), answer] {
        // The buttons of the form that votes on `name`: up, then down.
        let buttons = |site: &mut Reddit| {
            let page = get(site, "cy", &path);
            let mut forms = all(&page, "<form", "</form>").into_iter();
            let hidden = format!("name=\"id\" value=\"{name}\"");
            let form = forms
                .find(|form| form.contains("/post/vote") && form.contains(&hidden))
                .unwrap();
            let buttons = all(form, "<button", ">").into_iter();
            let buttons = buttons.map(|tag| {
                let pressed = attribute(tag, "aria-pressed").unwrap();
                (attribute(tag, "value").unwrap(), pressed == "true")
            });
            (buttons.collect::<Vec<_>>(), sent(form))
        };
        let none = [("1".to_owned(), false), ("-1".to_owned(), false)];
        let (before, bodies) = buttons(&mut site);
        assert_eq!(before, none);
        post(&mut site, "cy", "/post/vote", &bodies[0]);
        let (voted, bodies) = buttons(&mut site);
        assert_eq!(voted, [("0".to_owned(), true), ("-1".to_owned(), false)]);
        post(&mut site, "cy", "/post/vote", &bodies[0]);
        assert_eq!(buttons(&mut site).0, none);
    }
}

#[test]
fn a_search_finds_what_has_every_word() {
    let (mut site, _, _) = site();
    for (query, there) in [
        ("q=BEANS+they", true),
        ("q=beans+leeks", false),
        ("q=eans", false),
        ("q=beans&sr=allotment", true),
        ("q=beans&sr=kites", false),
        ("q=allotments&type=communities", true),
        ("q=good&type=comments", true),
        ("q=bob&type=people", true),
        ("q=nobodyatall&type=people", false),
        ("q=", false),
    ] {
        let page = get(&mut site, "ann", &format!("/search?{query}"));
        assert_eq!(page.contains("<article"), there, "{query}");
        // Programs find the same.
        let path = format!("/search?{query}");
        let reply = ask(&mut site, "ann", [API, "GET", &path, ""]);
        let found: Value = serde_json::from_slice(reply.body.bytes()).unwrap();
        let found = found["data"]["children"].as_array().unwrap();
        assert_eq!(!found.is_empty(), there, "{query}");
    }
}

#[test]
fn a_beginning_has_pictures_flair_pinned_posts_and_deleted_accounts() {
    let mut site = beginning();
    let list = get(&mut site, "bob", "/r/kites/");
    let titles = ["rules", "new", "photo"].map(|title| list.find(&format!(">{title}</a>")));
    assert!(titles.is_sorted() && titles[0].is_some(), "{titles:?}");
    let highlights = all(&list, "<details class=\"highlights\"", "</details>");
    assert!(highlights.len() == 1 && highlights[0].contains(">rules</a>"));
    assert!(!highlights[0].contains(">new</a>"));
    let new = get(&mut site, "bob", "/r/kites/new");
    assert!(!new.contains("class=\"highlights\""));
    assert_eq!(new.matches("class=\"pin\"").count(), 1);
    let icon = "<img class=\"badge\" src=\"/media/red%20kite.jpg\"";
    assert!(list.contains(icon) && list.contains("<div class=\"banner "));
    assert!(list.contains("<span>Built &lt;it&gt;</span>"));
    // Elsewhere it is a post like any other.
    let front = get(&mut site, "bob", "/r/all/new");
    assert!(!front.contains("class=\"pin\"") && front.find(">new<") < front.find(">rules<"));

    let file = all(&list, "src=\"/media/", "\"")[0];
    let file = ask(
        &mut site,
        "bob",
        [HOST, "GET", &format!("/media/{file}"), ""],
    );
    assert_eq!(
        (file.status, file.header("Content-Type")),
        (200, Some("image/jpeg"))
    );
    assert_eq!(file.body.bytes(), [1]);
    let none = ask(&mut site, "bob", [HOST, "GET", "/media/blue.jpg", ""]);
    assert_eq!(none.status, 404);

    let path = all(&list, "<h2><a href=\"", "\"")[2];
    let page = get(&mut site, "bob", path);
    assert_eq!(page.matches("class=\"asker\"").count(), 1);
    assert_eq!(page.matches("class=\"moderator\"").count(), 1);
    assert!(page.contains("[deleted]") && !page.contains("/user/[deleted]"));
}

/// Pinned posts are above the others, so a page can have them alone.
#[test]
fn a_page_with_only_pinned_posts_is_not_empty() {
    let mut site = beginning();
    let page = get(&mut site, "bob", "/r/kites/?limit=1");
    assert!(page.contains(">rules</a>") && !page.contains("no posts here"));
    let next = all(&page, "<p class=\"more\"><a class=\"button\" href=\"", "\"")[0];
    assert!(get(&mut site, "bob", next).contains(">new</a>"));
}

/// A head has no body, a site has its name in any case, and there are no
/// others.
#[test]
fn a_request_is_read_as_http_has_it() {
    let mut site = beginning();
    let mut reply = |name: &str, method: &str, path: &str| {
        let reply = ask(&mut site, "ann", [name, method, path, ""]);
        (
            reply.status,
            reply.header("Content-Type").map(str::to_owned),
            reply.body.is_empty(),
        )
    };
    let [page, json] = [
        "text/html; charset=utf-8",
        "application/json; charset=UTF-8",
    ]
    .map(|kind| Some(kind.to_owned()));
    assert_eq!(reply(HOST, "HEAD", "/"), (200, page.clone(), true));
    assert_eq!(
        reply("WWW.Reddit.com:443", "GET", "/"),
        (200, page.clone(), false)
    );
    assert_eq!(
        reply("OAUTH.reddit.com:443", "GET", "/"),
        (200, json, false)
    );
    assert_eq!(reply("other.test", "GET", "/"), (404, page.clone(), false));
    assert_eq!(
        reply(HOST, "GET", "/r/kites#t3_1"),
        (200, page.clone(), false)
    );
}

/// Examples of the syntax in Reddit Help's Formatting Guide.
#[test]
fn formatting_guide_examples() {
    let mut different = Vec::new();
    for (text, html) in [
        ("___bold-italic___", "<strong><em>bold-italic</em></strong>"),
        (
            "__bold__ and _italic_",
            "<strong>bold</strong> and <em>italic</em>",
        ),
        (
            ">!The **winner**!<",
            "<span class=\"spoiler-text\" tabindex=\"0\"><span>The <strong>winner</strong></span></span>",
        ),
        ("a >!secret!<", "<span>secret</span>"),
        (
            "^first ^(several words)",
            "<sup>first</sup> <sup>several words</sup>",
        ),
        ("a  \nb\\\nc", "<p>a<br>b<br>c</p>"),
        ("a&nbsp;b&#x2005;c", "a&nbsp;b&#x2005;c"),
        (r"\*a\* and \^x", "*a* and ^x"),
        (
            "[birds][a]\n\n[a]: https://example.org",
            "href=\"https://example.org\"",
        ),
        (
            "[birds](https://example.org \"Pictures\")",
            "title=\"Pictures\"",
        ),
        ("# Birds", "<h1>Birds</h1>"),
        ("Birds\n=====", "<h1>Birds</h1>"),
        (
            "- a\n- b\n   1. c\n   2. d",
            "<ol><li>c</li><li>d</li></ol>",
        ),
        (
            "> a\n> > b",
            "<blockquote><p>a</p><blockquote><p>b</p></blockquote></blockquote>",
        ),
        (
            "|a|b|c|\n|:---|---:|:---:|\n|1|2|3|",
            "<td class=\"right\">2</td><td class=\"center\">3</td>",
        ),
        (
            "~~~~\n```\nx < y\n```\n~~~~",
            "<pre><code>```\nx &lt; y\n```</code></pre>",
        ),
        (
            "````\n```\nx\n```\n````",
            "<pre><code>```\nx\n```</code></pre>",
        ),
        ("    a\n      b", "<pre><code>a\n  b</code></pre>"),
        ("a\n\n* * *\n\nb", "<p>a</p><hr><p>b</p>"),
    ] {
        let found = shown(text);
        if !found.contains(html) {
            different.push((text, found));
        }
    }
    assert!(different.is_empty(), "{different:#?}");
}

#[test]
fn references_and_spoilers_keep_the_text_rules() {
    let html = shown("[**view**][GUIDE]\n\n[guide]: /guide 'A & B'");
    assert!(html.contains("href=\"/guide\""));
    assert!(html.contains("title=\"A &amp; B\""));
    assert!(html.contains("<strong>view</strong></a>"));
    assert!(!html.contains("[guide]:"));
    let html = shown("```\n[guide]: /in-code\n```\n\n[view][guide]");
    assert!(html.contains("[guide]: /in-code"));
    assert!(!html.contains("href=\"/in-code\""));
    let html = shown("[x][a]\n\n[a]: javascript:bad\n\n>!<b>!!<\n\n`&nbsp; ^x`");
    assert!(!html.contains("href=\"javascript:"));
    assert!(!html.contains("<b>"));
    assert!(html.contains("<code>&amp;nbsp; ^x</code>"));
}
