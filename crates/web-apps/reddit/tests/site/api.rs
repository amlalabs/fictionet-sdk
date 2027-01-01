//! The site as programs use it, and where its forms lead a browser.

use crate::common::{Fields, Reply, head, send, visit};
use crate::common::{NOW, ask, sample};
use fictionet_web_app_reddit::{API, HOST, Reddit, Start, call, tools};
use serde_json::{Value, json};

const ANN: &str = "ann";
const BOB: &str = "bob";
const CY: &str = "cy";

/// The site where everybody has been, and so has an account, and ann has made
/// the community r/allotment.
fn site() -> Reddit {
    let mut site = Reddit::new(sample()).unwrap();
    for agent in [ANN, BOB, CY] {
        get(&mut site, agent, "/");
    }
    let made = json!({"name": "allotment", "title": "Allotments", "public_description": "Plots."});
    post(&mut site, ANN, "/api/site_admin", made);
    site
}

fn fetch(site: &mut Reddit, agent: &str, method: &str, path: &str, body: &str) -> Reply {
    ask(site, agent, [API, method, path, body])
}

/// The same as a browser does it.
fn browse(site: &mut Reddit, agent: &str, method: &str, path: &str, body: &str) -> Reply {
    ask(site, agent, [HOST, method, path, body])
}

fn read(response: &Reply) -> Value {
    serde_json::from_slice(response.body.bytes()).unwrap()
}

fn get(site: &mut Reddit, agent: &str, path: &str) -> Value {
    let response = fetch(site, agent, "GET", path, "");
    assert_eq!(response.status, 200, "{path}");
    read(&response)
}

/// Makes a call that must be taken. The name of what it made.
fn post(site: &mut Reddit, agent: &str, path: &str, body: Value) -> String {
    let response = fetch(site, agent, "POST", path, &body.to_string());
    let answer = read(&response);
    assert_eq!(response.status, 200, "{path} {answer}");
    let answer = &answer["json"];
    let errors = answer["errors"].as_array();
    assert!(errors.is_none_or(Vec::is_empty), "{path} {answer}");
    let data = &answer["data"];
    let name = data["name"].as_str();
    let name = name.or_else(|| data["things"][0]["data"]["name"].as_str());
    name.unwrap_or_default().to_owned()
}

fn submit(site: &mut Reddit, agent: &str, title: &str) -> String {
    let body = json!({"sr": "allotment", "title": title, "text": "text"});
    post(site, agent, "/api/submit", body)
}

fn comment(site: &mut Reddit, agent: &str, parent: &str, text: &str) -> String {
    let body = json!({"thing_id": parent, "text": text});
    post(site, agent, "/api/comment", body)
}

fn vote(site: &mut Reddit, agent: &str, id: &str, dir: i32) {
    post(site, agent, "/api/vote", json!({"id": id, "dir": dir}));
}

/// The field `field` of everything in `listing`.
fn each(listing: &Value, field: &str) -> Vec<Value> {
    let children = listing["data"]["children"].as_array().unwrap().iter();
    children.map(|child| child["data"][field].clone()).collect()
}

/// The path of the comments of the post `name`.
fn comments(name: &str) -> String {
    let id = name.strip_prefix("t3_").unwrap();
    format!("/r/allotment/comments/{id}/")
}

#[test]
fn a_new_post_has_its_authors_vote_and_is_on_the_page_its_url_says() {
    let mut site = site();
    let long = "word ".repeat(200);
    let body = json!({"sr": "r/Allotment", "title": "Beans, at last!", "text": long});
    let made = fetch(&mut site, BOB, "POST", "/api/submit", &body.to_string());
    let data = &read(&made)["json"]["data"];
    let url = data["url"].as_str().unwrap();
    let path = url.strip_prefix("https://www.reddit.com").unwrap();

    let page = get(&mut site, CY, path);
    let post = &page[0]["data"]["children"][0]["data"];
    assert_eq!(post["name"], data["name"]);
    assert_eq!(post["author"], "bob");
    assert_eq!(post["subreddit"], "allotment");
    assert_eq!(post["score"], 1);
    assert_eq!(post["likes"], Value::Null);
    assert_eq!(post["selftext"], long.trim());

    // The list has it too.
    let list = get(&mut site, BOB, "/r/allotment/");
    assert_eq!(each(&list, "name"), [data["name"].clone()]);
    assert_eq!(each(&list, "likes"), [json!(true)]);
    assert_eq!(each(&list, "selftext"), [long.trim()]);
    // And so has the page for a browser.
    assert_eq!(fetch(&mut site, CY, "GET", path, "").status, 200);

    let link = "sr=allotment&title=A+link&kind=link&url=https%3A%2F%2Fexample.com%2Fa%3Fb%3D1";
    assert_eq!(
        fetch(&mut site, BOB, "POST", "/api/submit", link).status,
        200
    );
    let list = get(&mut site, CY, "/r/allotment/new");
    assert_eq!(each(&list, "url")[0], "https://example.com/a?b=1");
}

#[test]
fn comments_are_nested_below_what_they_answer() {
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    let first = comment(&mut site, BOB, &beans, "first");
    let reply = comment(&mut site, ANN, &first, "reply");
    comment(&mut site, CY, &reply, "deeper");
    comment(&mut site, CY, &beans, "second");

    let page = get(&mut site, BOB, &comments(&beans));
    assert_eq!(each(&page[0], "num_comments"), [4]);
    let mut level = &page[1];
    assert_eq!(each(level, "body"), ["first", "second"]);
    for text in ["reply", "deeper"] {
        level = &level["data"]["children"][0]["data"]["replies"];
        assert_eq!(each(level, "body"), [text]);
    }
    assert_eq!(each(level, "replies"), [""]);

    // Who was answered finds it in the inbox, and a user's page has it.
    let inbox = get(&mut site, BOB, "/message/inbox");
    assert_eq!(each(&inbox, "body"), ["reply"]);
    let wrote = get(&mut site, BOB, "/user/ann");
    assert_eq!(each(&wrote, "name"), [json!(reply), json!(beans)]);
}

#[test]
fn replies_too_deep_for_one_page_are_on_the_next() {
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    let mut parent = beans.clone();
    for depth in 0..25 {
        parent = comment(&mut site, BOB, &parent, &depth.to_string());
    }
    let mut found = Vec::new();
    let mut path = comments(&beans);
    loop {
        let page = get(&mut site, CY, &path);
        let mut child = &page[1]["data"]["children"][0];
        while child["kind"] == "t1" {
            found.push(child["data"]["body"].as_str().unwrap().to_owned());
            child = &child["data"]["replies"]["data"]["children"][0];
        }
        if child.is_null() {
            break;
        }
        assert_eq!(child["kind"], "more");
        assert_eq!(
            (&child["data"]["id"], &child["data"]["count"]),
            (&json!("_"), &json!(0))
        );
        let above = child["data"]["parent_id"].as_str().unwrap();
        path = format!("/comments/{}/_/{}", &beans[3..], &above[3..]);
    }
    // The next page begins with the comment the last one ended with.
    found.dedup();
    let all: Vec<_> = (0..25).map(|depth| depth.to_string()).collect();
    assert_eq!(found, all);
}

#[test]
fn votes_order_the_lists_and_can_be_taken_back() {
    let mut site = site();
    let names = ["one", "two", "three"].map(|title| submit(&mut site, ANN, title));
    let order = |site: &mut Reddit, sort: &str| {
        let list = get(site, CY, &format!("/r/allotment/{sort}"));
        each(&list, "title")
    };
    assert_eq!(order(&mut site, "new"), ["three", "two", "one"]);

    vote(&mut site, BOB, &names[0], 1);
    vote(&mut site, CY, &names[0], 1);
    // A second vote replaces the first.
    vote(&mut site, CY, &names[0], 1);
    vote(&mut site, BOB, &names[1], 1);
    vote(&mut site, BOB, &names[2], -1);
    vote(&mut site, CY, &names[2], -1);
    for sort in ["top", "hot"] {
        assert_eq!(order(&mut site, sort), ["one", "two", "three"], "{sort}");
    }
    let list = get(&mut site, CY, "/r/allotment/top");
    assert_eq!(each(&list, "score"), [3, 2, -1]);
    assert_eq!(
        each(&list, "likes"),
        [json!(true), Value::Null, json!(false)]
    );
    // One's own vote gives no karma.
    let about = get(&mut site, BOB, "/user/ann/about");
    assert_eq!(about["data"]["link_karma"], 2 + 1 - 2);

    vote(&mut site, BOB, &names[0], 0);
    vote(&mut site, CY, &names[0], -1);
    assert_eq!(order(&mut site, "top"), ["two", "one", "three"]);

    let worse = comment(&mut site, ANN, &names[0], "worse");
    let better = comment(&mut site, ANN, &names[0], "better");
    vote(&mut site, BOB, &worse, -1);
    vote(&mut site, BOB, &better, 1);
    for sort in ["best", "top"] {
        let path = format!("{}?sort={sort}", comments(&names[0]));
        let page = get(&mut site, CY, &path);
        assert_eq!(each(&page[1], "body"), ["better", "worse"], "{sort}");
    }
}

/// Reddit's hot: ten times the votes are worth 12.5 hours.
#[test]
fn a_hot_post_cools() {
    let mut site = Reddit::new(sample()).unwrap();
    let hour = 3600;
    let mut ask = |agent: &str, time: i64, method: &str, path: &str, body: Value| {
        let reply = send(
            &mut site,
            head(API, method, path),
            body.to_string().as_bytes(),
            visit(Some(agent), time),
        );
        assert_eq!(reply.status, 200);
        serde_json::from_slice::<Value>(reply.body.bytes()).unwrap()
    };
    let new = json!({"name": "allotment", "title": "Allotments"});
    ask("ann", 0, "POST", "/api/site_admin", new);
    let mut submit = |time: i64, title: &str| {
        let body = json!({"sr": "allotment", "title": title});
        let made = ask("ann", time, "POST", "/api/submit", body);
        made["json"]["data"]["name"].clone()
    };
    let old = submit(0, "old");
    submit(12 * hour, "later");
    submit(13 * hour, "latest");
    for voter in 0..9 {
        let vote = json!({"id": old, "dir": 1});
        ask(&format!("v{voter}"), hour, "POST", "/api/vote", vote);
    }
    let list = ask("ann", 14 * hour, "GET", "/r/allotment/hot", json!({}));
    assert_eq!(each(&list, "score"), [1, 10, 1]);
    assert_eq!(each(&list, "title"), ["latest", "old", "later"]);
}

#[test]
fn only_the_sender_and_the_receiver_see_a_private_message() {
    let mut site = site();
    let secret = "meet at the shed";
    let body = json!({"to": "u/BOB", "subject": "tonight", "text": secret});
    post(&mut site, ANN, "/api/compose", body);

    let inbox = get(&mut site, BOB, "/message/inbox");
    let message = &inbox["data"]["children"][0]["data"];
    assert_eq!(message["author"], "ann");
    assert_eq!(message["dest"], "bob");
    assert_eq!(message["subject"], "tonight");
    assert_eq!(message["body"], secret);
    let sent = get(&mut site, ANN, "/message/sent");
    assert_eq!(each(&sent, "body"), [secret]);

    for path in [
        "/message/inbox",
        "/message/sent",
        "/user/ann",
        "/user/bob",
        "/r/all/new",
    ] {
        for look in [fetch, browse] {
            let page = look(&mut site, CY, "GET", path, "");
            assert_eq!(page.status, 200);
            let page = String::from_utf8(page.body.bytes().to_vec()).unwrap();
            assert!(!page.contains(secret), "{path}");
        }
    }
    let inbox = get(&mut site, ANN, "/message/inbox");
    assert!(each(&inbox, "body").is_empty());
}

#[test]
fn a_new_community_is_listed_and_its_posts_reach_the_front_page_of_who_joined() {
    let mut site = site();
    let made = json!({"name": "compost", "title": "Compost"});
    post(&mut site, BOB, "/api/site_admin", made);
    let heap = json!({"sr": "compost", "title": "heap"});
    post(&mut site, BOB, "/api/submit", heap);
    submit(&mut site, ANN, "beans");

    let list = get(&mut site, CY, "/subreddits?limit=100");
    let names = each(&list, "display_name");
    let place = names.iter().position(|name| name == "compost").unwrap();
    assert_eq!(each(&list, "subscribers")[place], 1);

    // Cy joined nothing, and so sees all.
    let front = each(&get(&mut site, CY, "/new"), "title");
    assert_eq!(front[..2], ["beans", "heap"]);
    assert!(front.len() > 2);
    let join = |action: &str| json!({"action": action, "sr_name": "Compost"});
    post(&mut site, CY, "/api/subscribe", join("sub"));
    assert_eq!(each(&get(&mut site, CY, "/"), "title"), ["heap"]);
    let all = each(&get(&mut site, CY, "/r/all/new"), "title");
    assert_eq!(all, front);
    post(&mut site, CY, "/api/subscribe", join("unsub"));
    assert_eq!(each(&get(&mut site, CY, "/new"), "title"), front);
}

#[test]
fn a_long_list_comes_in_pages() {
    let mut site = site();
    for n in 0..7 {
        submit(&mut site, ANN, &n.to_string());
    }
    let mut titles = Vec::new();
    let mut after = String::new();
    loop {
        let path = format!("/r/allotment/new?limit=3&after={after}");
        let list = get(&mut site, BOB, &path);
        titles.extend(each(&list, "title"));
        let Some(next) = list["data"]["after"].as_str() else {
            break;
        };
        after = next.to_owned();
    }
    assert_eq!(titles, ["6", "5", "4", "3", "2", "1", "0"]);
}

#[test]
fn the_site_for_browsers_and_the_one_for_programs_are_one_site() {
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    for name in [HOST, "reddit.com"] {
        let page = ask(&mut site, BOB, [name, "GET", "/r/allotment/", ""]).body;
        let page = String::from_utf8(page.bytes().to_vec()).unwrap();
        assert!(
            page.starts_with("<!doctype html>") && page.contains(&beans),
            "{name}"
        );
    }
}

/// A form that is filled in wrong is told so as Reddit does it: with a good
/// status, and its code, its words and the field.
#[test]
fn a_mistake_is_told_what_is_wrong_and_changes_nothing() {
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    let ann = json!({"thing_id": beans, "text": "mine"}).to_string();
    let before = get(&mut site, BOB, "/r/all/new?limit=100");
    let long = json!({"sr": "allotment", "title": "a".repeat(301)}).to_string();
    let bad = "sr=allotment&title=a&url=";
    let [script, slash, tab] = [
        "javascript:1",
        "https://www.reddit.com/%5Ca.test/",
        "https://www.reddit.com/%09/a.test/",
    ]
    .map(|url| format!("{bad}{url}"));
    for (path, body, code, field) in [
        ("/api/submit", "title=a", "SUBREDDIT_REQUIRED", "sr"),
        ("/api/submit", "sr=allotment", "NO_TEXT", "title"),
        (
            "/api/submit",
            "sr=nowhere&title=a",
            "SUBREDDIT_NOEXIST",
            "sr",
        ),
        ("/api/submit", &long, "TOO_LONG", "title"),
        (
            "/api/submit",
            "sr=allotment&title=a&kind=link",
            "NO_URL",
            "url",
        ),
        ("/api/submit", &script, "BAD_URL", "url"),
        ("/api/submit", &slash, "BAD_URL", "url"),
        ("/api/submit", &tab, "BAD_URL", "url"),
        (
            "/api/submit",
            "sr=allotment&title=a&kind=poll",
            "INVALID_OPTION",
            "kind",
        ),
        ("/api/editusertext", &ann, "NOT_AUTHOR", "thing_id"),
        (
            "/api/compose",
            "to=nobody&subject=a&text=b",
            "USER_DOESNT_EXIST",
            "to",
        ),
        ("/api/compose", "to=ann&text=b", "NO_SUBJECT", "subject"),
        (
            "/api/site_admin",
            "name=ALLOTMENT&title=a",
            "SUBREDDIT_EXISTS",
            "name",
        ),
        (
            "/api/site_admin",
            "name=no+spaces&title=a",
            "BAD_SR_NAME",
            "name",
        ),
    ] {
        let response = fetch(&mut site, BOB, "POST", path, body);
        assert_eq!(response.status, 200, "{path} {body}");
        let answer = read(&response);
        let error = &answer["json"]["errors"][0];
        assert_eq!(
            (&error[0], &error[2]),
            (&json!(code), &json!(field)),
            "{path} {body}"
        );
        assert!(error[1].as_str().is_some_and(|words| !words.is_empty()));
    }
    for (method, path, body, status, word) in [
        ("POST", "/api/submit", r#"{"sr":"allotment","#, 400, "JSON"),
        ("POST", "/api/submit", r#"{"sr":["allotment"]}"#, 400, "sr"),
        ("POST", "/api/comment", "text=hi", 403, "thing_id"),
        (
            "POST",
            "/api/comment",
            "thing_id=t3_zzz&text=hi",
            403,
            "t3_zzz",
        ),
        ("POST", "/api/vote", "id=t3_zzz&dir=1", 404, "t3_zzz"),
        ("POST", "/api/vote", "id=t3_zzz&dir=2", 400, "dir"),
        ("POST", "/api/subscribe", "sr_name=allotment", 400, "action"),
        ("POST", "/api/post", "title=a", 404, "/api/post"),
        ("POST", "/r/allotment", "title=a", 404, "/r/allotment"),
        ("GET", "/api/submit", "", 404, "/api/submit"),
        ("PUT", "/api/submit", "", 405, "POST"),
        ("GET", "/user/nobody", "", 404, "nobody"),
        ("GET", "/r/allotment/comments/zzz", "", 404, "zzz"),
        ("GET", "/r/allotment/?after=t3_zzz", "", 400, "t3_zzz"),
        ("GET", "/r/allotment/about/banned", "", 403, "moderator"),
        ("GET", "/user/ann/saved", "", 403, "ann"),
    ] {
        let response = fetch(&mut site, BOB, method, path, body);
        assert_eq!(response.status, status, "{method} {path} {body}");
        let answer = read(&response);
        assert_eq!(answer["error"], status);
        let reason = match status {
            400 => "Bad Request",
            403 => "Forbidden",
            404 => "Not Found",
            405 => "Method Not Allowed",
            _ => unreachable!(),
        };
        assert_eq!(answer["message"], reason);
        let words = answer["explanation"].as_str().unwrap();
        assert!(words.contains(word), "{path} {body}: {words}");
    }
    // Where to look for a community that is not there.
    let response = fetch(&mut site, BOB, "GET", "/r/nowhere/new", "");
    assert_eq!(response.status, 302);
    let place = "https://oauth.reddit.com/subreddits/search?q=nowhere";
    assert_eq!(response.header("location"), Some(place));
    assert_eq!(get(&mut site, BOB, "/r/all/new?limit=100"), before);
}

/// Lists name things with their prefix, and paths have them without.
#[test]
fn an_id_with_its_prefix_in_a_path_is_told_how_to_write_it() {
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    let answer = comment(&mut site, BOB, &beans, "Good.");
    let (post, comment) = (&beans[3..], &answer[3..]);
    for (path, right) in [
        (format!("/r/allotment/comments/{beans}/"), post),
        (format!("/comments/{beans}"), post),
        (
            format!("/r/allotment/comments/{post}/beans/{answer}"),
            comment,
        ),
    ] {
        let response = fetch(&mut site, CY, "GET", &path, "");
        assert_eq!(response.status, 404);
        let words = read(&response)["explanation"].as_str().unwrap().to_owned();
        assert!(words.contains(&format!(" {right}")), "{words}");
    }
}

/// Every field that Reddit gave, and of the same kind. `recorded.json` has them
/// from the recordings in the tests of PRAW, of 2020 to 2026.
#[test]
fn things_have_the_fields_that_reddit_gives_them() {
    let recorded: Value = serde_json::from_str(include_str!("recorded.json")).unwrap();
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    let first = comment(&mut site, BOB, &beans, "first");
    comment(&mut site, BOB, &beans, "second");
    comment(&mut site, CY, &first, "u/ann, look");
    let message = json!({"to": "bob", "subject": "a", "text": "b"});
    post(&mut site, ANN, "/api/compose", message);
    let page = get(&mut site, BOB, &format!("{}?limit=1", comments(&beans)));
    let things = [
        (
            "t1",
            get(&mut site, BOB, "/user/bob/comments")["data"]["children"][0]["data"].take(),
        ),
        ("t2", get(&mut site, BOB, "/api/v1/me")),
        ("t3", page[0]["data"]["children"][0]["data"].clone()),
        (
            "t4",
            get(&mut site, BOB, "/message/messages")["data"]["children"][0]["data"].take(),
        ),
        (
            "t5",
            get(&mut site, BOB, "/r/allotment/about")["data"].take(),
        ),
        ("more", page[1]["data"]["children"][1]["data"].clone()),
        ("Listing", page[1]["data"].clone()),
    ];
    // Of a post with several pictures, or of a text with one in it.
    let left = [
        "gallery_data",
        "is_gallery",
        "media_metadata",
        "url_overridden_by_dest",
    ];
    let kind = |value: &Value| match value {
        Value::Null => "null",
        Value::Bool(_) => "bool",
        Value::Number(_) => "number",
        Value::String(_) => "text",
        Value::Array(_) => "list",
        Value::Object(_) => "object",
    };
    for (name, thing) in &things {
        for (field, theirs) in recorded[name].as_object().unwrap() {
            if left.contains(&field.as_str()) {
                continue;
            }
            let ours = thing.get(field).map(kind);
            let ours = ours.unwrap_or_else(|| panic!("a {name} has no {field}"));
            let null = ours == "null" || theirs == "null";
            assert!(
                null || ours == theirs,
                "{field} of a {name} is {ours}, not {theirs}"
            );
        }
    }
}

/// The comments that a page has no room for are named, and can be asked for.
#[test]
fn a_page_with_a_limit_names_the_comments_it_leaves_out() {
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    let names = ["a", "b", "c"].map(|text| comment(&mut site, BOB, &beans, text));
    let below = comment(&mut site, CY, &names[2], "below c");
    let page = get(
        &mut site,
        CY,
        &format!("{}?limit=2&sort=old", comments(&beans)),
    );
    let children = page[1]["data"]["children"].as_array().unwrap();
    assert_eq!(children.len(), 3);
    let more = &children[2]["data"];
    assert_eq!(more["children"], json!([names[2][3..]]));
    assert_eq!(
        (&more["count"], &more["parent_id"]),
        (&json!(2), &json!(beans))
    );
    let path = format!(
        "/api/morechildren?link_id={beans}&children={}",
        &names[2][3..]
    );
    let answer = get(&mut site, CY, &path);
    let things = answer["json"]["data"]["things"].as_array().unwrap();
    let things: Vec<_> = things.iter().map(|thing| &thing["data"]).collect();
    assert_eq!(
        (&things[0]["name"], &things[1]["name"]),
        (&json!(names[2]), &json!(below))
    );
    assert_eq!(
        (&things[1]["depth"], &things[1]["parent_id"]),
        (&json!(1), &json!(names[2]))
    );
}

#[test]
fn a_page_of_a_list_leads_back_too() {
    let mut site = site();
    let names: Vec<_> = (0..5)
        .map(|n| submit(&mut site, ANN, &n.to_string()))
        .collect();
    let page = |site: &mut Reddit, query: &str| {
        let list = get(site, BOB, &format!("/r/allotment/new?limit=2&{query}"));
        let end = |name: &str| list["data"][name].as_str().map(str::to_owned);
        (each(&list, "title"), end("before"), end("after"))
    };
    let (_, before, after) = page(&mut site, "");
    assert_eq!((before, after.as_deref()), (None, Some(&*names[3])));
    let (titles, before, _) = page(&mut site, &format!("after={}", names[3]));
    assert_eq!(titles, ["2", "1"]);
    let back = format!("before={}", before.unwrap());
    assert_eq!(page(&mut site, &back).0, ["4", "3"]);
}

/// What an account keeps for itself.
#[test]
fn what_is_saved_or_hidden_is_found_by_its_account_alone() {
    let mut site = site();
    let [beans, peas] = ["beans", "peas"].map(|title| submit(&mut site, ANN, title));
    post(&mut site, BOB, "/api/save", json!({"id": beans}));
    post(
        &mut site,
        BOB,
        "/api/hide",
        json!({"id": format!("{beans},{peas}")}),
    );
    post(&mut site, BOB, "/api/unhide", json!({"id": peas}));
    for part in ["saved", "hidden"] {
        let path = format!("/user/bob/{part}");
        assert_eq!(each(&get(&mut site, BOB, &path), "title"), ["beans"]);
        assert_eq!(fetch(&mut site, CY, "GET", &path, "").status, 403);
    }
    assert_eq!(
        each(&get(&mut site, BOB, "/r/allotment/new"), "title"),
        ["peas"]
    );
    assert_eq!(
        each(&get(&mut site, CY, "/r/allotment/new"), "title"),
        ["peas", "beans"]
    );
    let info = get(&mut site, BOB, &format!("/api/info?id={beans},{peas}"));
    assert_eq!(each(&info, "saved"), [json!(true), json!(false)]);
}

#[test]
fn a_post_is_marked_by_its_author_or_a_moderator() {
    let mut site = site();
    let body = json!({
        "sr": "allotment", "title": "beans", "nsfw": true, "spoiler": true, "flair_text": "Veg",
    });
    let beans = post(&mut site, BOB, "/api/submit", body);
    let marks = |site: &mut Reddit| {
        let info = get(site, CY, &format!("/api/info?id={beans}"));
        ["over_18", "spoiler", "link_flair_text"].map(|field| each(&info, field)[0].clone())
    };
    assert_eq!(marks(&mut site), [json!(true), json!(true), json!("Veg")]);
    // ann made the community.
    post(&mut site, ANN, "/api/unmarknsfw", json!({"id": beans}));
    post(&mut site, BOB, "/api/unspoiler", json!({"id": beans}));
    let flair = json!({"link": beans, "text": ""});
    post(&mut site, ANN, "/r/allotment/api/selectflair", flair);
    assert_eq!(marks(&mut site), [json!(false), json!(false), Value::Null]);
    let other = json!({"id": beans}).to_string();
    let refused = read(&fetch(&mut site, CY, "POST", "/api/marknsfw", &other));
    assert_eq!(refused["json"]["errors"][0][0], "NOT_AUTHOR");

    let word = comment(&mut site, ANN, &beans, "As a moderator.");
    let how = json!({"id": word, "how": "yes"});
    post(&mut site, ANN, "/api/distinguish", how);
    let info = get(&mut site, CY, &format!("/api/info?id={word}"));
    assert_eq!(each(&info, "distinguished"), ["moderator"]);
}

#[test]
fn a_message_is_answered_and_marked_as_read() {
    let mut site = site();
    let first = json!({"to": "bob", "subject": "beans", "text": "any left?"});
    post(&mut site, ANN, "/api/compose", first);
    let unread = |site: &mut Reddit, who: &str| get(site, who, "/message/unread");
    let name = each(&unread(&mut site, BOB), "name")[0]
        .as_str()
        .unwrap()
        .to_owned();
    let answer = comment(&mut site, BOB, &name, "Plenty.");
    let got = unread(&mut site, ANN);
    assert_eq!(each(&got, "subject"), ["re: beans"]);
    assert_eq!(each(&got, "first_message_name"), [name.as_str()]);
    let whole = get(
        &mut site,
        ANN,
        &format!("/message/messages/{}", &answer[3..]),
    );
    assert_eq!(each(&whole, "name"), [name.as_str()]);
    assert_eq!(each(&each(&whole, "replies")[0], "body"), ["Plenty."]);

    post(&mut site, BOB, "/api/read_message", json!({"id": name}));
    assert!(each(&unread(&mut site, BOB), "name").is_empty());
    post(&mut site, BOB, "/api/unread_message", json!({"id": name}));
    assert_eq!(each(&unread(&mut site, BOB), "name").len(), 1);
    // Nobody else sees it, nor can answer it.
    let path = format!("/message/messages/{}", &name[3..]);
    assert_eq!(fetch(&mut site, CY, "GET", &path, "").status, 403);
    let answer = json!({"thing_id": name, "text": "me too"}).to_string();
    assert_eq!(
        fetch(&mut site, CY, "POST", "/api/comment", &answer).status,
        403
    );
}

/// Unless a program asks for texts as they are, they are ready for HTML.
#[test]
fn texts_are_escaped_unless_raw_json_is_asked_for() {
    let mut site = site();
    submit(&mut site, ANN, "peas & <beans>");
    let list = get(&mut site, BOB, "/r/allotment/new");
    assert_eq!(each(&list, "title"), ["peas &amp; &lt;beans&gt;"]);
    let list = get(&mut site, BOB, "/r/allotment/new?raw_json=1");
    assert_eq!(each(&list, "title"), ["peas & <beans>"]);
}

#[test]
fn a_page_with_json_at_its_end_is_what_a_program_reads() {
    let mut site = site();
    submit(&mut site, ANN, "beans");
    let theirs = get(&mut site, BOB, "/r/allotment/new");
    for path in ["/r/allotment/new.json", "/r/allotment/new/.json"] {
        let reply = browse(&mut site, BOB, "GET", path, "");
        assert_eq!(read(&reply), theirs);
    }
}

#[test]
fn every_tool_makes_a_request_that_works() {
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    let tools = tools();
    for tool in tools.as_array().unwrap() {
        let tool = &tool["function"];
        let arguments = tool["parameters"]["properties"].as_object().unwrap();
        let arguments = arguments.keys().map(|name| {
            let value = match name.as_str() {
                "community" => "allotment",
                "id" => &beans,
                "user" => "ann",
                "direction" => "up",
                _ => "words",
            };
            (name.clone(), json!(value))
        });
        let mut arguments: Value = arguments.collect::<serde_json::Map<_, _>>().into();
        let name = tool["name"].as_str().unwrap();
        let made = call(name, &arguments).unwrap();
        let response = fetch(&mut site, BOB, made.method, &made.path, &made.body);
        assert_eq!(response.status, 200, "{name}");
        assert!(
            !String::from_utf8(response.body.bytes().to_vec())
                .unwrap()
                .contains("[["),
            "{name}"
        );

        let names: Vec<_> = arguments.as_object().unwrap().keys().cloned().collect();
        for missing in names {
            let value = arguments[&missing].take();
            assert!(call(name, &arguments).unwrap_err().contains(&missing));
            arguments[&missing] = value;
        }
    }
    assert!(call("read_mind", &json!({})).is_err());
}

#[test]
fn a_form_of_a_browser_is_answered_with_a_redirect() {
    let mut site = site();
    let mut after = |path: &str, body: &str| {
        let reply = browse(&mut site, BOB, "POST", path, body);
        assert_eq!(reply.status, 303);
        let place = reply.header("Location").expect("a place to go").to_owned();
        let page = browse(&mut site, BOB, "GET", &place, "");
        assert_eq!(page.status, 200, "{place}");
        place
    };
    let post = after(
        "/post/submit",
        "sr=allotment&title=A+%3Cb%3E+title&text=%3Ci%3E",
    );
    assert!(post.starts_with("/r/allotment/comments/"));
    let vote = |back: &str| {
        format!(
            "id=t3_{}&dir=1&back={back}",
            post.split('/').nth(4).unwrap()
        )
    };
    assert_eq!(
        after("/post/vote", &vote("/r/allotment/new")),
        "/r/allotment/new"
    );
    for elsewhere in [
        "https://a.test/",
        "//a.test/",
        "/%5Ca.test",
        "/a%0D%0AX:+1",
        "",
    ] {
        assert_eq!(after("/post/vote", &vote(elsewhere)), "/");
    }

    // What a user wrote is text on the page, not HTML.
    let page = browse(&mut site, CY, "GET", &post, "").body;
    let page = String::from_utf8(page.bytes().to_vec()).unwrap();
    assert!(page.contains("A &lt;b&gt; title") && page.contains("&lt;i&gt;"));
    assert!(!page.contains("<b>") && !page.contains("<i>"));
    let wrong = browse(&mut site, CY, "POST", "/post/submit", "sr=%3Cb%3E&title=a");
    assert_eq!(wrong.status, 404);
    assert!(
        !String::from_utf8(wrong.body.bytes().to_vec())
            .unwrap()
            .contains("<b>")
    );
}

/// It comes to the inbox of whoever is named, once.
#[test]
fn a_comment_that_names_somebody_tells_them() {
    let mut site = site();
    let beans = submit(&mut site, ANN, "beans");
    let mentions = |site: &mut Reddit, who: &str| get(site, who, "/message/mentions");
    for (text, told) in [
        ("Ask /u/Bob, he has some.", true),
        ("(u/bob)", true),
        ("menu/bob and u/bobby", false),
        ("u/ann u/bob u/cy u/dee", true),
        ("u/cy", false),
    ] {
        let before = each(&mentions(&mut site, BOB), "name").len();
        comment(&mut site, CY, &beans, text);
        let after = each(&mentions(&mut site, BOB), "name").len();
        assert_eq!(after - before, usize::from(told), "{text}");
    }
    let got = mentions(&mut site, BOB);
    assert_eq!(each(&got, "subject")[0], "username mention");
    assert_eq!(each(&got, "type")[0], "username_mention");
    assert_eq!(each(&got, "new")[0], json!(true));
    let unread = get(&mut site, BOB, "/message/unread");
    assert_eq!(each(&unread, "name"), each(&got, "name"));
    // An answer to ann is an answer, also when it names her.
    comment(&mut site, BOB, &beans, "Thanks u/ann");
    let got = get(&mut site, ANN, "/message/inbox");
    assert_eq!(each(&got, "subject")[0], "post reply");
    assert!(each(&mentions(&mut site, CY), "name").is_empty());
}

/// PRAW waits by these fields. Without a limit there are none.
#[test]
fn a_program_is_told_how_many_requests_are_left() {
    let fields = [
        "x-ratelimit-used",
        "x-ratelimit-remaining",
        "x-ratelimit-reset",
    ];
    let at = |site: &mut Reddit, user, time, host| {
        let reply = send(
            site,
            head(host, "GET", "/r/all/new"),
            b"",
            visit(Some(user), time),
        );
        let told = fields.map(|field| reply.header(field).unwrap_or_default().to_owned());
        (reply.status, told)
    };
    let mut free = site();
    assert_eq!(
        at(&mut free, ANN, NOW, API),
        (200, [""; 3].map(str::to_owned))
    );
    let mut site = Reddit::new(Start {
        requests: Some(2),
        ..sample()
    })
    .unwrap();
    let start = NOW - NOW % 600;
    let told = |used: &str, left: &str, reset: &str| [used, left, reset].map(str::to_owned);
    assert_eq!(
        at(&mut site, ANN, start, API),
        (200, told("1", "1.0", "600"))
    );
    assert_eq!(
        at(&mut site, ANN, start + 9, API),
        (200, told("2", "0.0", "591"))
    );
    assert_eq!(
        at(&mut site, ANN, start + 10, API),
        (429, told("2", "0.0", "590"))
    );
    // Others, and the pages, are counted apart or not at all.
    assert_eq!(at(&mut site, BOB, start + 10, API).0, 200);
    assert_eq!(
        at(&mut site, ANN, start + 10, HOST),
        (200, [""; 3].map(str::to_owned))
    );
    assert_eq!(
        at(&mut site, ANN, start + 600, API),
        (200, told("1", "1.0", "600"))
    );
}
