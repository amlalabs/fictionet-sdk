use super::{NOW, body, get, post, send, site};
use fictionet_web_app_paste::{Action, Pastes};

const LOGIN: &str = "/api/api_login.php";
const API: &str = "/api/api_post.php";
const RAW: &str = "/api/api_raw.php";
const ANN: &str = "api_dev_key=two&api_user_name=Ann&api_user_password=++the+key++";

fn login(site: &mut Pastes) -> String {
    let key = body(post(site, LOGIN, ANN));
    assert_eq!(key.len(), 32);
    assert!(key.bytes().all(|b| b.is_ascii_hexdigit()));
    format!("api_dev_key=two&api_user_key={key}")
}

#[test]
fn a_developer_can_post_as_a_guest_but_cannot_delete_it() {
    let mut site = site();
    let data = "api_dev_key=app&api_paste_code=++one%26two%2B%0A&api_option=paste";
    let reply = send(&mut site, NOW, Some("Ann"), "POST", API, data);
    assert_eq!(reply.status, 200);
    let url = body(reply);
    let key = url.strip_prefix("https://pastebin.com/").unwrap();
    assert_eq!(key.len(), 8);
    let event = &site.events()[0];
    assert!(event.user.is_none());
    assert!(matches!(&event.action, Action::Create {developer:Some(name),..} if name == "Ann"));
    assert_eq!(
        body(get(&mut site, None, &format!("/raw/{key}"))),
        "  one&two+\n"
    );
    let auth = login(&mut site);
    let data = format!("{auth}&api_option=delete&api_paste_key={key}");
    assert_eq!(
        body(post(&mut site, API, &data)),
        "Bad API request, invalid permission to remove paste"
    );
}

#[test]
fn a_login_replaces_only_that_users_previous_api_key() {
    let mut site = site();
    let old = login(&mut site);
    let other = body(post(
        &mut site,
        LOGIN,
        "api_dev_key=app&api_user_name=Max&api_user_password=two",
    ));
    let new = login(&mut site);
    assert_ne!(old, new);
    let data = format!("{old}&api_option=paste&api_paste_code=lost");
    assert_eq!(
        body(post(&mut site, API, &data)),
        "Bad API request, invalid or expired api_user_key"
    );
    let data = format!("{old}&api_option=list");
    assert_eq!(
        body(post(&mut site, API, &data)),
        "Bad API request, invalid api_user_key"
    );
    let data = format!("api_dev_key=app&api_user_key={other}&api_option=userdetails");
    assert!(body(post(&mut site, API, &data)).contains("<user_account_type>1</user_account_type>"));
    let info = body(post(
        &mut site,
        API,
        &format!("{new}&api_option=userdetails"),
    ));
    assert_eq!(
        info,
        "<user>\n<user_name>Ann</user_name>\n<user_format_short>text</user_format_short>\n\
        <user_expiration>N</user_expiration>\n<user_avatar_url></user_avatar_url>\n\
        <user_private>0</user_private>\n<user_website></user_website>\n\
        <user_email>ann@example.test</user_email>\n<user_location>A &amp; B</user_location>\n\
        <user_account_type>0</user_account_type>\n</user>"
    );
    let reply = send(
        &mut site,
        i64::MAX,
        None,
        "POST",
        API,
        &format!("{new}&api_option=list"),
    );
    assert_eq!(body(reply), "No pastes found.");
}

#[test]
fn the_list_has_the_documented_xml_and_the_raw_api_is_for_the_owner() {
    let mut site = site();
    let auth = login(&mut site);
    let data = format!(
        "{auth}&api_option=paste&api_paste_code=%C3%A9%0A&api_paste_private=2\
        &api_paste_name=A%26B%3C1&api_paste_expire_date=1H&api_paste_format=cpp&api_folder_key=f1"
    );
    let url = body(post(&mut site, API, &data));
    let key = url.strip_prefix("https://pastebin.com/").unwrap();
    assert_eq!(site.paste(key).unwrap().draft.folder.as_deref(), Some("f1"));
    let list = format!("{auth}&api_option=list");
    let xml = body(post(&mut site, API, &list));
    assert_eq!(
        xml,
        format!(
            "<paste>\n<paste_key>{key}</paste_key>\n\
        <paste_date>1800000000</paste_date>\n<paste_title>A&amp;B&lt;1</paste_title>\n\
        <paste_size>3</paste_size>\n<paste_expire_date>1800003600</paste_expire_date>\n\
        <paste_private>2</paste_private>\n<paste_format_long>C++</paste_format_long>\n\
        <paste_format_short>cpp</paste_format_short>\n<paste_url>{url}</paste_url>\n\
        <paste_hits>0</paste_hits>\n</paste>"
        )
    );
    let data = format!("api_option=show_paste&api_paste_key={key}");
    let token = body(post(
        &mut site,
        LOGIN,
        "api_dev_key=app&api_user_name=Max&api_user_password=two",
    ));
    let wrong = format!("api_dev_key=app&api_user_key={token}&{data}");
    assert_eq!(
        body(post(&mut site, RAW, &wrong)),
        "Bad API request, invalid permission to view this paste or invalid api_paste_key"
    );
    for path in [RAW, API] {
        assert_eq!(
            body(post(&mut site, path, &format!("{auth}&{data}"))),
            "é\n"
        );
    }
    let remove = format!("{auth}&api_option=delete&api_paste_key={key}");
    assert_eq!(body(post(&mut site, API, &remove)), "Paste Removed");
    assert_eq!(body(post(&mut site, API, &list)), "No pastes found.");
    assert_eq!(site.paste(key).unwrap().deleted, Some(NOW));
}

#[test]
fn invalid_forms_give_the_documented_reason_without_a_write() {
    let mut site = site();
    assert_eq!(
        body(get(&mut site, None, LOGIN)),
        "Bad API request, use POST request, not GET"
    );
    for (path, data, message) in [
        (API, "api_option=list", "invalid api_dev_key"),
        (API, "api_dev_key=app", "invalid api_option"),
        (LOGIN, "api_dev_key=app", "invalid POST parameters"),
        (
            LOGIN,
            "api_dev_key=app&api_user_name=Ann&api_user_password=the+key",
            "invalid login",
        ),
        (
            LOGIN,
            "api_dev_key=app&api_user_name=Out&api_user_password=three",
            "account not active",
        ),
        (
            API,
            "api_dev_key=app&api_option=paste",
            "api_paste_code was empty",
        ),
        (
            API,
            "api_dev_key=app&api_option=list",
            "invalid api_user_key",
        ),
        (
            RAW,
            "api_dev_key=app&api_option=paste",
            "invalid api_option",
        ),
    ] {
        let reply = post(&mut site, path, data);
        assert_eq!(reply.status, 422);
        assert_eq!(body(reply), format!("Bad API request, {message}"));
    }
    for (option, message) in [
        ("api_paste_format=unknown", "invalid api_paste_format"),
        ("api_paste_private=3", "invalid api_paste_private"),
        ("api_paste_private=2", "invalid api_paste_private"),
        ("api_paste_expire_date=11M", "invalid api_paste_expire_date"),
        (
            "api_folder_key=f1",
            "you can't add paste to folder as guest",
        ),
        ("api_user_key=lost", "invalid api_user_key"),
    ] {
        let data = format!("api_dev_key=app&api_option=paste&api_paste_code=x&{option}");
        assert_eq!(
            body(post(&mut site, API, &data)),
            format!("Bad API request, {message}")
        );
    }
    assert_eq!(site.events(), []);
    assert_eq!(site.pastes(), []);
}

#[test]
fn pastes_are_listed_newest_first_with_a_default_limit_and_a_maximum() {
    let mut start = super::start();
    for i in 0..1002 {
        start.pastes.push(fictionet_web_app_paste::Paste {
            author: Some("Ann".into()),
            key: format!("s{i}"),
            created: i,
            draft: fictionet_web_app_paste::Draft {
                text: "x".into(),
                ..Default::default()
            },
            ..Default::default()
        });
    }
    let mut site = Pastes::new(start).unwrap();
    let auth = login(&mut site);
    for (limit, count) in [("", 50), ("0", 1), ("1", 1), ("37", 37), ("1001", 1000)] {
        let data = format!("{auth}&api_option=list&api_results_limit={limit}");
        let xml = body(post(&mut site, API, &data));
        assert_eq!(xml.matches("<paste>").count(), count);
        assert!(xml.starts_with("<paste>\n<paste_key>s1001</paste_key>"));
    }
}
