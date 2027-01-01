use super::{Headers, PEER, Reply, Request, exchange, head, visit};
use super::{change, replay, site};
use fictionet_web_app_github::{
    API, Action, Change, GitHub, NewRepository, RAW, Scope, call, tools,
};
use serde_json::{Value, json};

fn send(s: &mut GitHub, user: &str, method: &str, path: &str, v: &Value) -> Reply {
    exchange(
        s,
        head(API, method, path),
        v.to_string().as_bytes(),
        visit((!user.is_empty()).then_some(user), 100),
    )
}
fn data(reply: &Reply) -> Value {
    serde_json::from_slice(reply.body.bytes()).unwrap()
}

#[test]
fn api_merges_a_reviewed_change_and_raw_serves_it() {
    let mut s = site();
    let root = "/repos/ann/book";
    let mut api = |user, method, path: &str, v: Value, status| {
        let response = send(&mut s, user, method, &format!("{root}/{path}"), &v);
        assert_eq!(
            response.status,
            status,
            "{path} {}",
            String::from_utf8_lossy(response.body.bytes())
        );
        data(&response)
    };
    let base = api("", "GET", "branches/main", Value::Null, 200);
    api(
        "bob",
        "POST",
        "git/refs",
        json!({"ref":"refs/heads/work","sha":base["commit"]["sha"]}),
        201,
    );
    api(
        "bob",
        "PUT",
        "contents/notes",
        json!({"message":"New chapter","branch":"work","content":"SGVsbG8K"}),
        201,
    );
    let pull = api(
        "bob",
        "POST",
        "pulls",
        json!({"title":"Chapter","head":"work","base":"main"}),
        201,
    );
    assert_eq!(pull["changed_files"], 1);
    assert_eq!(pull["additions"], 1);
    let changes = api("", "GET", "pulls/1/files", Value::Null, 200);
    assert_eq!(changes[0]["filename"], "notes");
    let review = json!({"path":"notes","line":1,"body":"Looks good","side":"RIGHT","commit_id":pull["head"]["sha"]});
    api("ann", "POST", "pulls/1/comments", review, 201);
    api(
        "ann",
        "POST",
        "pulls/1/reviews",
        json!({"event":"APPROVE","comments":[]}),
        200,
    );
    api(
        "ann",
        "PUT",
        "pulls/1/merge",
        json!({"sha":base["commit"]["sha"]}),
        409,
    );
    let result = api(
        "ann",
        "PUT",
        "pulls/1/merge",
        json!({"merge_method":"squash","sha":pull["head"]["sha"]}),
        200,
    );
    assert_eq!(result["merged"], true);
    check_raw(&mut s);
    replay(&s);
}

#[test]
fn model_calls_page_and_cache_the_same_issues_as_rest() {
    let mut s = site();
    assert!(
        tools()
            .as_array()
            .unwrap()
            .iter()
            .any(|tool| tool["function"]["name"] == "open_issue")
    );
    for title in ["One", "Two", "Three"] {
        let call = call(
            "open_issue",
            &json!({"repo":"ann/book","title":title,"body":"Hi @bob"}),
        )
        .unwrap();
        assert_eq!(
            exchange(
                &mut s,
                call.request(PEER),
                call.body.as_bytes(),
                visit(Some("ann"), 6)
            )
            .status,
            201
        );
    }
    let req = head(API, "GET", "/repos/ann/book/issues?per_page=1&page=2");
    let reader = visit(Some("bob"), 8);
    let page = exchange(&mut s, req, &[], reader);
    assert_eq!(data(&page)[0]["title"], "Two");
    assert!(
        page.header("Link")
            .unwrap()
            .contains("page=3>; rel=\"next\"")
    );
    let fields = [("If-None-Match".into(), page.header("ETag").unwrap().into())];
    let cached = exchange(
        &mut s,
        Request {
            fields: &fields,
            ..req
        },
        &[],
        reader,
    );
    assert_eq!(cached.status, 304);
    assert_eq!(cached.body.bytes(), b"");
    assert_eq!(
        cached.header("x-ratelimit-remaining"),
        page.header("x-ratelimit-remaining")
    );
    assert_eq!(s.notifications().len(), 3);
    assert_eq!(
        send(&mut s, "bob", "PUT", "/notifications", &Value::Null).status,
        204
    );
    assert!(s.notifications().iter().all(|n| n.read.is_some()));
}

#[test]
fn private_repositories_are_hidden_from_public_tokens_and_expired_tokens_fail() {
    let mut s = site();
    s.act(
        "ann",
        5,
        Action::Create(NewRepository {
            name: "hidden".into(),
            private: true,
            auto_init: true,
            ..NewRepository::default()
        }),
    )
    .unwrap();
    s.act(
        "ann",
        6,
        Action::Token {
            secret: "limited".into(),
            scopes: [Scope::PublicRepo].into(),
            expires: Some(10),
        },
    )
    .unwrap();
    let fields = [("Authorization".into(), "Bearer limited".into())];
    let token = Request {
        fields: &fields,
        ..head(API, "GET", "/repos/ann/hidden")
    };
    let user = visit(None, 7);
    assert_eq!(exchange(&mut s, token, &[], user).status, 404);
    let file = Request {
        fields: &fields,
        ..head(RAW, "GET", "/ann/hidden/main/README.md")
    };
    assert_eq!(exchange(&mut s, file, &[], user).status, 404);
    let search = exchange(
        &mut s,
        Request {
            path_and_query: "/search/repositories?q=hidden",
            ..token
        },
        &[],
        user,
    );
    assert_eq!(data(&search)["total_count"], 0);
    assert_eq!(exchange(&mut s, token, &[], visit(None, 10)).status, 401);
    assert_eq!(
        send(&mut s, "ann", "GET", token.path_and_query, &Value::Null).status,
        200
    );
    replay(&s);
}

#[test]
fn webhook_payloads_are_snapshots_and_removed_text_disappears_from_search() {
    let mut s = site();
    let url = "https://example.org/receive";
    s.act(
        "ann",
        4,
        change(Change::Hook {
            url: url.into(),
            events: ["issue_comment".into()].into(),
        }),
    )
    .unwrap();
    let path = "/repos/ann/book/issues";
    assert_eq!(
        send(&mut s, "ann", "POST", path, &json!({"title":"Notes"})).status,
        201
    );
    let comment = send(
        &mut s,
        "bob",
        "POST",
        &format!("{path}/1/comments"),
        &json!({"body":"old bridge"}),
    );
    let id = data(&comment)["id"].clone();
    let query = "/search/issues?q=bridge";
    assert_eq!(
        data(&send(&mut s, "", "GET", query, &Value::Null))["total_count"],
        1
    );
    let delete = send(
        &mut s,
        "bob",
        "DELETE",
        &format!("{path}/comments/{id}"),
        &Value::Null,
    );
    assert_eq!(delete.status, 204);
    assert_eq!(
        data(&send(&mut s, "", "GET", query, &Value::Null))["total_count"],
        0
    );
    let deliveries = s.deliveries();
    assert_eq!(deliveries.len(), 2);
    assert_eq!(deliveries[0].body["comment"]["body"], "old bridge");
    assert_eq!(deliveries[0].url, url);
    assert_eq!(deliveries[1].body["action"], "deleted");
    replay(&s);
}

#[test]
fn graphql_returns_only_fields_requested_by_the_client() {
    let mut s = site();
    let v = json!({"query":"mutation IssueCreate($input: CreateIssueInput!) {createIssue(input: $input){issue{id title}}}",
        "variables":{"input":{"title":"A","repositoryId":format!("R_{}",s.repository("ann/book").unwrap().id)}}});
    let result = send(&mut s, "ann", "POST", "/graphql", &v);
    let id = data(&result)["data"]["createIssue"]["issue"]["id"].clone();
    assert!(id.is_string());
    let query = json!({"query":"fragment row on Issue {number title} query IssueList($repo:String!,$owner:String!){ repository(owner:$owner,name:$repo){issues(first:3){nodes{...row}}}}",
        "variables":{"repo":"book","owner":"ann"}});
    let result = send(&mut s, "ann", "POST", "/graphql", &query);
    assert_eq!(
        data(&result),
        json!({"data":{"repository":{"issues":{"nodes":[{"number":1,"title":"A"}]}}}})
    );
}

fn check_raw(s: &mut GitHub) {
    let raw = exchange(
        s,
        head(RAW, "GET", "/ann/book/main/notes"),
        &[],
        visit(None, 0),
    );
    assert_eq!(raw.body.bytes(), b"Hello\n");
}

#[test]
fn attaching_a_tree_and_tag_to_a_commit_exposes_the_blob() {
    let mut s = site();
    let mut write = |kind: &str, v: Value| {
        let path = format!("/repos/ann/book/git/{kind}");
        let reply = send(&mut s, "ann", "POST", &path, &v);
        assert_eq!(
            reply.status,
            201,
            "{}",
            String::from_utf8_lossy(reply.body.bytes())
        );
        data(&reply)
    };
    let blob = write("blobs", json!({"content":"hello\n"}));
    assert_eq!(blob["sha"], "ce013625030ba8dba906f756967f9e9ca394464a");
    let tree = write(
        "trees",
        json!({"tree":[
            {"path":"a/b/hello","mode":"100755","type":"blob","sha":blob["sha"]},
            {"path":"a/readme","mode":"100644","type":"blob","content":"Read me"}
        ]}),
    );
    let commit = write(
        "commits",
        json!({"message":"Note","tree":tree["sha"],"parents":[]}),
    );
    let tag = write(
        "tags",
        json!({"tag":"spring","message":"Spring","object":commit["sha"],"type":"commit"}),
    );
    write("refs", json!({"ref":"refs/tags/spring","sha":tag["sha"]}));
    let raw = head(RAW, "GET", "/ann/book/spring/a/b/hello");
    assert_eq!(
        exchange(&mut s, raw, &[], visit(None, 0)).body.bytes(),
        b"hello\n"
    );
    let tree_url = format!(
        "/repos/ann/book/git/trees/{}?recursive=1",
        tree["sha"].as_str().unwrap()
    );
    assert_eq!(
        data(&send(&mut s, "", "GET", &tree_url, &Value::Null))["tree"]
            .as_array()
            .unwrap()
            .len(),
        4
    );
    let delete = send(
        &mut s,
        "ann",
        "DELETE",
        "/repos/ann/book/git/refs/tags/spring",
        &Value::Null,
    );
    assert_eq!(delete.status, 204);
    assert_eq!(exchange(&mut s, raw, &[], visit(None, 0)).status, 404);
    let id = blob["sha"].as_str().unwrap().parse().unwrap();
    assert_eq!(
        &*s.repository("ann/book")
            .unwrap()
            .git
            .object(id)
            .unwrap()
            .data,
        b"hello\n"
    );
    replay(&s);
}

#[test]
fn review_comments_are_validated_and_published_together() {
    let mut s = site();
    let root = "/repos/ann/book";
    let branch = json!({"ref":"refs/heads/topic","sha":s.repository("ann/book").unwrap().git.resolve("main")});
    let file = json!({"branch":"topic","message":"Draft","content":"YQpiCg=="});
    let pull = json!({"title":"Propose a change","head":"topic","base":"main"});
    for (method, route, body) in [
        ("POST", "git/refs", branch),
        ("PUT", "contents/notes", file),
        ("POST", "pulls", pull),
    ] {
        assert_eq!(
            send(&mut s, "bob", method, &format!("{root}/{route}"), &body).status,
            201
        );
    }
    let url = format!("{root}/pulls/1/reviews");
    let review = |line| {
        json!({
            "body":"Please revise", "event":"REQUEST_CHANGES",
            "comments":[
                {"body":"@cy where does this go?","path":"notes","line":1,"side":"RIGHT"},
                {"body":"Spell this out","path":"notes","line":line,"side":"RIGHT"}
            ]
        })
    };
    let before = s.events().to_vec();
    assert_eq!(send(&mut s, "ann", "POST", &url, &review(3)).status, 422);
    assert_eq!(s.events(), before);
    let result = send(&mut s, "ann", "POST", &url, &review(2));
    assert_eq!(result.status, 200);
    let id = data(&result)["id"].clone();
    let url = format!("{url}/{id}/comments");
    let notes = data(&send(&mut s, "bob", "GET", &url, &Value::Null));
    assert_eq!(notes.as_array().unwrap().len(), 2);
    assert_eq!(notes[0]["pull_request_review_id"], id);
    assert_ne!(notes[0]["id"], notes[1]["id"]);
    assert_eq!(notes[1]["line"], 2);
    assert!(
        s.notifications()
            .iter()
            .any(|n| n.user == "cy" && n.reason == "mention")
    );
    replay(&s);
}

#[test]
fn repeated_reactions_return_the_original_and_only_the_author_can_remove_it() {
    let mut s = site();
    let root = "/repos/ann/book/issues";
    send(&mut s, "ann", "POST", root, &json!({"title":"Discuss"}));
    let comment = send(
        &mut s,
        "bob",
        "POST",
        &format!("{root}/1/comments"),
        &json!({"body":"Read this"}),
    );
    let id = data(&comment)["id"].clone();
    for url in [
        format!("{root}/1/reactions"),
        format!("{root}/comments/{id}/reactions"),
    ] {
        let body = json!({"content":"heart"});
        let reply = send(&mut s, "cy", "POST", &url, &body);
        assert_eq!(reply.status, 201);
        let before = s.events().len();
        let again = send(&mut s, "cy", "POST", &url, &body);
        assert_eq!(again.status, 200);
        assert_eq!(data(&again), data(&reply));
        assert_eq!(s.events().len(), before);
        let wrong = format!("{url}?content=eyes");
        assert_eq!(
            data(&send(&mut s, "", "GET", &wrong, &Value::Null)),
            json!([])
        );
        let reaction = format!("{url}/{}", data(&reply)["id"]);
        assert_eq!(
            send(&mut s, "bob", "DELETE", &reaction, &Value::Null).status,
            403
        );
        assert_eq!(
            send(&mut s, "cy", "DELETE", &reaction, &Value::Null).status,
            204
        );
        assert_eq!(
            data(&send(&mut s, "", "GET", &url, &Value::Null)),
            json!([])
        );
    }
    replay(&s);
}

#[test]
fn reusing_a_name_does_not_restore_notifications_from_the_old_repository() {
    let mut s = site();
    let url = "/repos/ann/book/issues";
    send(&mut s, "bob", "POST", url, &json!({"title":"Original"}));
    let inbox = "/notifications";
    let result = data(&send(&mut s, "ann", "GET", inbox, &Value::Null));
    assert_eq!(result[0]["subject"]["title"], "Original");
    s.act("ann", 101, change(Change::Delete)).unwrap();
    s.act(
        "ann",
        102,
        Action::Create(NewRepository {
            name: "book".into(),
            ..NewRepository::default()
        }),
    )
    .unwrap();
    send(&mut s, "ann", "POST", url, &json!({"title":"New"}));
    assert_eq!(
        data(&send(&mut s, "ann", "GET", inbox, &Value::Null)),
        json!([])
    );
    assert_eq!(s.notifications().len(), 1);
    replay(&s);
}

#[test]
fn unlisted_gist_edits_and_deletion_remain_in_the_history() {
    let mut s = site();
    let initial = json!({"public":false,"files":{"notes":{"content":"First"}}});
    let gist = send(&mut s, "cy", "POST", "/gists", &initial);
    assert_eq!(gist.status, 201);
    let url = format!("/gists/{}", data(&gist)["id"].as_str().unwrap());
    assert_eq!(
        data(&send(&mut s, "", "GET", "/gists/public", &Value::Null)),
        json!([])
    );
    assert_eq!(
        data(&send(&mut s, "", "GET", &url, &Value::Null))["files"]["notes"]["content"],
        "First"
    );
    let edit = json!({"files":{"notes":null,"more":{"content":"Second"}}});
    assert_eq!(send(&mut s, "ann", "PATCH", &url, &edit).status, 404);
    assert_eq!(send(&mut s, "cy", "PATCH", &url, &edit).status, 200);
    assert_eq!(send(&mut s, "cy", "DELETE", &url, &Value::Null).status, 204);
    assert_eq!(send(&mut s, "cy", "GET", &url, &Value::Null).status, 404);
    let old = s.gists().next().unwrap();
    assert_eq!(old.files["more"], "Second");
    assert_eq!(old.deleted, Some(100));
    assert!(s.events().iter().any(|event| matches!(&event.action,Action::Gist{files,..} if files.get("notes").is_some_and(|s|s=="First"))));
    replay(&s);
}

#[test]
fn model_tools_take_a_new_file_through_review_and_merge() {
    let mut s = site();
    let mut run = |user, name, mut args: Value, status| {
        args["repo"] = json!("ann/book");
        let request = call(name, &args).unwrap();
        let result = exchange(
            &mut s,
            request.request(PEER),
            request.body.as_bytes(),
            visit(Some(user), 5),
        );
        assert_eq!(
            result.status,
            status,
            "{name} {}",
            String::from_utf8_lossy(result.body.bytes())
        );
        data(&result)
    };
    let heads = run("bob", "branches", json!({}), 200);
    run(
        "bob",
        "create_branch",
        json!({"branch":"garden","sha":heads[0]["commit"]["sha"]}),
        201,
    );
    let path = "birds/new notes.md";
    run(
        "bob",
        "create_file",
        json!({"branch":"garden","path":path,"text":"Oak","message":"Name the tree"}),
        201,
    );
    let pull = run(
        "bob",
        "open_pull_request",
        json!({"base":"main","head":"garden","title":"Tree","body":"Please check"}),
        201,
    );
    let line =
        json!({"number":1,"path":path,"commit_id":pull["head"]["sha"],"line":1,"body":"Where?"});
    run("ann", "comment_on_line", line, 201);
    let notes = run("ann", "review_comments", json!({"number":1}), 200);
    assert_eq!(notes[0]["body"], "Where?");
    run(
        "ann",
        "review",
        json!({"number":1,"body":"","event":"APPROVE"}),
        200,
    );
    run(
        "ann",
        "merge",
        json!({"number":1,"merge_method":"rebase"}),
        200,
    );
    let file = run("ann", "read_file", json!({"path":path}), 200);
    assert_eq!(file["content"], "T2Fr");
    replay(&s);
}

#[test]
fn repository_creation_and_listing_use_graphql_variables_and_aliases() {
    let mut s = site();
    let create = json!({
        "query":"mutation Add($input: CreateRepositoryInput!) { createRepository(input:$input) {repository {name isPrivate}} }",
        "variables":{"input":{"name":"notes","visibility":"PRIVATE"}}
    });
    let listing = json!({
        "query":"query List($perPage:Int!) { repositoryOwner:viewer {repositories(first:$perPage) { nodes{name} pageInfo {hasNextPage endCursor} } } }",
        "variables":{"perPage":1}
    });
    let created = send(&mut s, "ann", "POST", "/graphql", &create);
    assert_eq!(
        data(&created)["data"]["createRepository"]["repository"]["isPrivate"],
        true
    );
    let list = send(&mut s, "ann", "POST", "/graphql", &listing);
    let result = data(&list);
    let repos = &result["data"]["repositoryOwner"]["repositories"];
    assert_eq!(repos["nodes"], json!([{"name":"notes"}]));
    assert_eq!(repos["pageInfo"]["hasNextPage"], true);
    let before = s.events().len();
    let cyclic = json!({"query":"fragment loop on Query { ...loop } query { ...loop }"});
    let invalid = send(&mut s, "ann", "POST", "/graphql", &cyclic);
    assert!(data(&invalid)["errors"].is_array());
    assert_eq!(s.events().len(), before);
    replay(&s);
}

#[test]
fn anonymous_rate_limit_resets_without_dropping_history() {
    let mut s = site();
    let before = s.events().to_vec();
    for remaining in (0..60).rev() {
        let reply = send(&mut s, "", "GET", "/users/ann", &Value::Null);
        assert_eq!(reply.status, 200);
        assert_eq!(
            reply.header("X-RateLimit-Remaining").unwrap(),
            remaining.to_string()
        );
    }
    assert_eq!(
        send(&mut s, "", "GET", "/users/ann", &Value::Null).status,
        403
    );
    let reply = exchange(
        &mut s,
        head(API, "GET", "/users/ann"),
        &[],
        visit(None, 3600),
    );
    assert_eq!(reply.status, 200);
    assert_eq!(reply.header("X-RateLimit-Remaining"), Some("59"));
    assert_eq!(s.events(), before);
}

#[test]
fn gist_links_follow_renames_and_stop_working_on_deletion() {
    use fictionet_web_app_github::{GIST, GIST_RAW, HOST};
    let mut s = site();
    let body = json!({"public":true,"files":{"bird list":{"content":"egret"}}});
    let created = data(&send(&mut s, "ann", "POST", "/gists", &body));
    let file = |value: &Value, name: &str| {
        let prefix = format!("https://{GIST_RAW}");
        value["files"][name]["raw_url"]
            .as_str()
            .unwrap()
            .strip_prefix(&prefix)
            .unwrap()
            .to_owned()
    };
    let get = |site: &mut GitHub, host, path| {
        exchange(site, head(host, "GET", path), &[], visit(None, 0))
    };
    let old = file(&created, "bird list");
    assert_eq!(get(&mut s, GIST_RAW, &old).body.bytes(), b"egret");
    let id = created["id"].as_str().unwrap();
    let url = format!("/gists/{id}");
    let address = format!("/{id}");
    let redirect = get(&mut s, GIST, &address);
    assert_eq!(
        redirect.header("Location").unwrap(),
        format!("https://{HOST}{url}")
    );
    assert_eq!(
        data(&send(&mut s, "bob", "GET", "/gists", &Value::Null)),
        json!([])
    );
    let rename = json!({"files":{"bird list":{"filename":"marsh"}}});
    let updated = data(&send(&mut s, "ann", "PATCH", &url, &rename));
    let new = file(&updated, "marsh");
    assert_eq!(get(&mut s, GIST_RAW, &old).status, 404);
    assert_eq!(get(&mut s, GIST_RAW, &new).body.bytes(), b"egret");
    assert_eq!(
        send(&mut s, "ann", "DELETE", &url, &Value::Null).status,
        204
    );
    assert_eq!(get(&mut s, GIST_RAW, &new).status, 404);
    assert_eq!(get(&mut s, GIST, &address).status, 404);
    replay(&s);
}
