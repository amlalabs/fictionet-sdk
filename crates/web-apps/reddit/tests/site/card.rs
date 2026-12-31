//! What stands beside the posts of a community: who came this week, and its
//! rules.

use crate::common::{NOW, ask, text, user};
use fictionet_web_app_common::Request;
use fictionet_web_app_reddit::{
    API, HOST, NewComment, NewCommunity, NewPost, NewUser, Reddit, Start,
};
use serde_json::Value;

const DESCRIPTION: &str = "What fits.

1. Be *kind*
2. Say how wet it is

   A photo <helps>.

   1. Of the bed
   2. Of the spade
3. No selling

Thanks for reading.";

/// A start where 340 visit r/garden in a week. ann wrote there twice this
/// week, bob once, a deleted account once, and cy only before.
fn start() -> Start {
    let comment = |author: &str| NewComment {
        author: author.into(),
        text: "Rain.".into(),
        hours_ago: 1.0,
        ..NewComment::default()
    };
    let post = |author: &str, hours_ago, comments| NewPost {
        community: "garden".into(),
        author: author.into(),
        title: "Weather".into(),
        hours_ago,
        comments,
        ..NewPost::default()
    };
    Start {
        users: ["ann", "bob", "cy"]
            .map(|name| NewUser {
                hours_ago: 300.0,
                ..user(name)
            })
            .into(),
        communities: vec![NewCommunity {
            name: "garden".into(),
            title: "Garden".into(),
            creator: "ann".into(),
            description: DESCRIPTION.into(),
            hours_ago: 300.0,
            subscribers: 7,
            weekly_visitors: 340,
            ..NewCommunity::default()
        }],
        posts: vec![
            post("ann", 2.0, ["ann", "bob", "[deleted]"].map(comment).into()),
            post("cy", 169.0, vec![]),
        ],
        ..Start::default()
    }
}

/// What `user` gets for `path` at `host`.
fn get(site: &mut Reddit, user: &str, host: &str, path: &str) -> String {
    let reply = ask(site, user, [host, "GET", path, ""]);
    assert_eq!(reply.status, 200, "{path}");
    text(reply)
}

/// The rules in `page`, and the text above them.
fn rules(page: &str) -> (&str, &str) {
    let (_, card) = page.split_once("<section class=\"card\">").unwrap();
    let (about, rules) = card.split_once("<ol class=\"rules\">").unwrap();
    (rules.split_once("<h3>Moderators").unwrap().0, about)
}

#[test]
fn the_card_counts_who_wrote_here_this_week_once() {
    let mut site = Reddit::new(start()).unwrap();
    let shows = |page: &str, visitors: usize, contributions: usize| {
        let numbers = format!(
            "<div><dt>{visitors}</dt><dd>Weekly visitors</dd></div>\
             <div><dt>{contributions}</dt><dd>Weekly contributions</dd></div>"
        );
        assert!(page.contains(&numbers), "{numbers}");
    };
    shows(&get(&mut site, "ann", HOST, "/r/garden/"), 342, 4);
    // cy reads, which does not count, and then writes.
    shows(&get(&mut site, "cy", HOST, "/r/garden/"), 342, 4);
    let post = site.posts()[0].id;
    let body = format!("thing_id={post}&text=Sun.");
    let reply = ask(&mut site, "cy", [API, "POST", "/api/comment", &body]);
    assert_eq!(reply.status, 200);
    shows(&get(&mut site, "ann", HOST, "/r/garden/"), 343, 5);
    let later = site.answer(&Request {
        time: NOW + 8 * 24 * 3600,
        host: HOST,
        method: "GET",
        path: "/r/garden/",
        ..Request::default()
    });
    shows(&text(later), 340, 0);
}

#[test]
fn a_rule_opens_when_it_has_a_longer_text() {
    let mut site = Reddit::new(start()).unwrap();
    let page = get(&mut site, "ann", HOST, "/r/garden/");
    let (rules, about) = rules(&page);
    assert!(rules.starts_with("<li>Be <em>kind</em></li><li><details><summary>"));
    assert!(rules.contains("<li>No selling</li></ol>"));
    assert_eq!(rules.matches("<details>").count(), 1);
    let (_, rule) = rules.split_once("<summary>").unwrap();
    let (name, longer) = rule.split_once("</summary>").unwrap();
    assert!(name.contains("Say how wet it is") && name.contains("#icon-chevron"));
    assert!(longer.contains(
        "<p>A photo &lt;helps&gt;.</p><ol><li>Of the bed</li><li>Of the spade</li></ol>"
    ));
    assert!(about.contains("<p>What fits.</p><p>Thanks for reading.</p>"));
}

#[test]
fn the_rules_are_the_same_for_a_program_and_in_a_report() {
    let mut site = Reddit::new(start()).unwrap();
    let answer = get(&mut site, "ann", API, "/r/garden/about/rules?raw_json=1");
    let answer: Value = serde_json::from_str(&answer).unwrap();
    let rules = answer["rules"].as_array().unwrap().iter();
    let rules: Vec<_> = rules
        .map(|rule| ["short_name", "description"].map(|name| rule[name].as_str().unwrap()))
        .collect();
    let longer = "A photo <helps>.\n\n1. Of the bed\n2. Of the spade";
    let names = ["Be *kind*", "Say how wet it is", "No selling"];
    assert_eq!(rules, [[names[0], ""], [names[1], longer], [names[2], ""]]);
    let post = site.posts()[0].id;
    let page = get(&mut site, "ann", HOST, &format!("/report?id={post}"));
    let choices = page.split("name=\"reason\" value=\"").skip(1);
    let choices: Vec<_> = choices.filter_map(|its| its.split('"').next()).collect();
    assert_eq!(choices[..3], names);
    assert!(!page.contains("value=\"Of the bed\""));
}
