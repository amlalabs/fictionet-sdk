//! The same site can be used outside a browser. No clock or network is needed.
use fictionet_core::{Address, Endpoint};
use fictionet_interface_http::{Bytes, Field, Origin, Reply, Request, Scheme, Site, Visit};
use fictionet_web_app_webmail::{Attachment, Compose, Error, Filter, Folder, Webmail};

const ANN: &str = "ann@example.test";
const BOB: &str = "bob@example.test";
const NOTE: &[u8] = b"From: sender@example.test\r\nSubject: <New> mail\r\n\r\nhello <world>\r\n";

fn pair() -> Webmail {
    let mut site = Webmail::default();
    site.add_account(ANN, "test account").unwrap();
    site.add_account(BOB, "sample").unwrap();
    site
}
fn visit(n: u8) -> Visit<'static> {
    Visit {
        user: None,
        unix_seconds: 1_700_000_000 + i64::from(n),
        random: std::array::from_fn(|i| i as u8 + n),
    }
}
const fn head<'a>(path: &'a str, method: &'a str, fields: &'a [Field]) -> Request<'a> {
    Request {
        origin: Origin {
            scheme: Scheme::Https,
            host: "mail.test",
            port: 443,
        },
        peer: Endpoint::new(Address::V4([192, 0, 2, 1]), 50_000),
        path_and_query: path,
        method,
        fields,
        length: None,
    }
}
fn ask(site: &mut Webmail, r: Request<'_>, bytes: &[u8], v: Visit<'_>) -> Reply<Bytes> {
    let mut upload = site.begin(r).unwrap();
    for chunk in bytes.chunks(3) {
        assert_eq!(site.receive(&mut upload, chunk).unwrap(), chunk.len());
    }
    site.finish(r, upload, &[], v)
}
fn login(site: &mut Webmail) -> Vec<Field> {
    let mut fields = vec![(
        "Content-Type".into(),
        b"application/x-www-form-urlencoded".to_vec(),
    )];
    let r = ask(
        site,
        head("/login", "POST", &fields),
        b"address=ann%40example.test&password=test+account",
        visit(1),
    );
    assert_eq!(r.status, 303);
    let raw =
        std::str::from_utf8(&r.fields.iter().find(|(k, _)| k == "Set-Cookie").unwrap().1).unwrap();
    assert!(raw.contains("; Secure"));
    fields.push(("Cookie".into(), raw.split(';').next().unwrap().into()));
    fields
}

#[test]
fn one_forward_only_and_copying_before_removal_keeps_the_original() {
    let mut site = pair();
    for (from, to) in [(ANN, BOB), (BOB, ANN)] {
        site.add_filter(
            from,
            Filter {
                contains: "NEW".into(),
                folder: Folder::Archive,
                forward: Some(to.into()),
            },
        )
        .unwrap();
    }
    let id = site.deliver(ANN, NOTE.into()).unwrap();
    assert_eq!(site.inbox(ANN).count(), 0);
    let letter = site
        .search(ANN, Some(Folder::Archive), "sEnder")
        .next()
        .unwrap()
        .clone();
    let outgoing = site.give_mail().unwrap();
    assert_eq!(outgoing.recipients[0].to, BOB);
    assert!(outgoing.bytes.ends_with(NOTE));
    site.deliver(BOB, outgoing.bytes).unwrap();
    assert_eq!(site.search(BOB, None, "new").count(), 1);
    assert!(site.give_mail().is_none());
    let other = site.clone();
    site.file(ANN, id, Folder::Trash).unwrap();
    assert_eq!(site.letter(ANN, id).unwrap().folder, Folder::Trash);
    assert_eq!(other.letter(ANN, id), Some(&letter));
    drop(site);
    assert_eq!(letter.raw.as_ref(), NOTE);
}

#[test]
fn a_download_is_binary_and_needs_a_live_login() {
    let mut site = pair();
    let content = vec![0, 255, 0, 13, 10, 128];
    site.send(
        BOB,
        Compose {
            to: ANN.into(),
            subject: "Report".into(),
            text: "<report>".into(),
            attachment: Some(Attachment {
                name: "report.bin".into(),
                bytes: content.clone(),
            }),
            ..Compose::default()
        },
        visit(5),
    )
    .unwrap();
    let message = site.give_mail().unwrap();
    let id = site.deliver(ANN, message.bytes).unwrap();
    let fields = login(&mut site);
    let show = head("/message/1", "GET", &fields);
    let page = ask(&mut site, show, &[], visit(6));
    let html = std::str::from_utf8(page.body.bytes()).unwrap();
    assert!(html.contains("&lt;report&gt;"));
    assert!(html.contains("report.bin"));
    let url = format!("/attachment/{id}/1");
    let download = ask(&mut site, head(&url, "GET", &fields), &[], visit(7));
    assert_eq!(download.body.bytes(), content);
    assert_eq!(
        ask(&mut site, head(&url, "GET", &[]), &[], visit(7)).status,
        303
    );
    let mut later = visit(9);
    later.unix_seconds += 86_400;
    assert_eq!(ask(&mut site, show, &[], later).status, 303);
}

#[test]
fn an_interrupted_or_unauthorized_submission_queues_nothing() {
    let mut site = pair();
    let fields = login(&mut site);
    let send = head("/send", "POST", &fields);
    let mut upload = site.begin(send).unwrap();
    let body = b"to=bob%40example.test&subject=sample&text=body";
    site.receive(&mut upload, body).unwrap();
    drop(upload);
    assert_eq!(ask(&mut site, send, body, visit(2)).status, 403);
    assert_eq!(site.search(ANN, None, "").count(), 0);
    assert!(site.give_mail().is_none());
    let reply = site
        .begin(Request {
            length: Some(u64::MAX),
            ..send
        })
        .unwrap_err();
    assert_eq!(reply.status, 413);
}

#[test]
fn an_invalid_submission_cannot_leave_a_sent_copy() {
    let mut site = pair();
    let result = site.send(
        ANN,
        Compose {
            to: BOB.into(),
            subject: "bad\r\nfield".into(),
            ..Compose::default()
        },
        visit(3),
    );
    assert_eq!(result, Err(Error::Message));
    assert_eq!(site.search(ANN, None, "").count(), 0);
    assert!(site.give_mail().is_none());
}

fn csrf(site: &mut Webmail, fields: &[Field]) -> String {
    let page = ask(site, head("/compose", "GET", fields), &[], visit(2));
    let html = std::str::from_utf8(page.body.bytes()).unwrap();
    html.split_once("name=\"csrf\" value=\"")
        .unwrap()
        .1
        .split_once('"')
        .unwrap()
        .0
        .into()
}

#[test]
fn multipart_submission_can_branch_before_the_last_part_and_then_diverge() {
    let mut site = pair();
    let mut fields = login(&mut site);
    let key = csrf(&mut site, &fields);
    fields[0].1 = b"multipart/form-data; boundary=slice".to_vec();
    let mut content = Vec::new();
    for (name, value) in [
        ("to", BOB),
        ("subject", "Pictures"),
        ("text", "The garden"),
        ("filename", "garden.bin"),
        ("csrf", &key),
    ] {
        content.extend_from_slice(
            format!(
                "--slice\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n{value}\r\n"
            )
            .as_bytes(),
        );
    }
    content.extend_from_slice(b"--slice\r\nContent-Disposition: form-data; name=\"file\"; filename=\"not-a-path.bin\"\r\nContent-Type: application/octet-stream\r\n\r\n\0\xff");
    let request = head("/send", "POST", &fields);
    let mut upload = site.begin(request).unwrap();
    for part in content.chunks(7) {
        assert_eq!(site.receive(&mut upload, part).unwrap(), part.len());
    }
    let mut copy = site.clone();
    let mut copy_upload = upload.clone();
    assert!(site.give_mail().is_none());
    for (app, piece) in [(&mut site, &mut upload), (&mut copy, &mut copy_upload)] {
        for part in b"xyz\r\n--slice--\r\n".chunks(2) {
            assert_eq!(app.receive(piece, part).unwrap(), part.len());
        }
    }
    assert_eq!(site.finish(request, upload, &[], visit(4)).status, 303);
    assert!(copy.give_mail().is_none());
    assert_eq!(copy.finish(request, copy_upload, &[], visit(4)).status, 303);
    let outgoing = site.give_mail().unwrap();
    assert_eq!(copy.give_mail().unwrap(), outgoing);
    site.deliver(BOB, outgoing.bytes).unwrap();
    assert_eq!(copy.inbox(BOB).count(), 0);
    let read = ask(
        &mut site,
        head("/attachment/1/1", "GET", &fields),
        &[],
        visit(6),
    );
    assert_eq!(read.body.bytes(), b"\0\xffxyz");
}

#[test]
fn a_browser_moves_spam_and_can_find_the_same_letter_afterward() {
    let mut site = pair();
    let fields = login(&mut site);
    let csrf = csrf(&mut site, &fields);
    let rule = format!("csrf={csrf}&folder=spam&contains=new");
    assert_eq!(
        ask(
            &mut site,
            head("/filter", "POST", &fields),
            rule.as_bytes(),
            visit(3)
        )
        .status,
        303
    );
    let number = site.deliver(ANN, NOTE.into()).unwrap();
    assert_eq!(site.letter(ANN, number).unwrap().folder, Folder::Spam);
    assert_eq!(site.inbox(ANN).count(), 0);
    let action = format!("csrf={csrf}&folder=archive&uid={number}");
    assert_eq!(
        ask(
            &mut site,
            head("/file", "POST", &fields),
            action.as_bytes(),
            visit(4)
        )
        .status,
        303
    );
    let page = ask(
        &mut site,
        head("/archive?q=sender", "GET", &fields),
        &[],
        visit(5),
    );
    assert!(
        std::str::from_utf8(page.body.bytes())
            .unwrap()
            .contains("&lt;New&gt; mail")
    );
    assert_eq!(site.search(ANN, None, "sender").count(), 1);
    assert_eq!(site.search(BOB, None, "sender").count(), 0);
    assert_eq!(
        ask(
            &mut site,
            head("/logout", "POST", &fields),
            action.as_bytes(),
            visit(6)
        )
        .status,
        303
    );
    assert_eq!(
        ask(&mut site, head("/message/1", "GET", &fields), &[], visit(7)).status,
        303
    );
}

#[test]
fn http_errors_render_html_pages_and_failed_login_keeps_the_form() {
    let mut site = pair();
    let form_headers = vec![(
        "Content-Type".into(),
        b"application/x-www-form-urlencoded".to_vec(),
    )];
    let bad_login = ask(
        &mut site,
        head("/login", "POST", &form_headers),
        b"address=ann%40example.test&password=wrong",
        visit(1),
    );
    assert_eq!(bad_login.status, 401);
    let html = std::str::from_utf8(bad_login.body.bytes()).unwrap();
    assert!(html.contains("<form action=\"/login\""), "{html}");
    assert!(html.contains("role=\"alert\""), "{html}");

    let fields = login(&mut site);
    let missing = ask(&mut site, head("/missing", "GET", &fields), &[], visit(2));
    assert_eq!(missing.status, 404);
    let missing_html = std::str::from_utf8(missing.body.bytes()).unwrap();
    assert!(missing_html.contains("<!doctype html>"), "{missing_html}");
    assert!(missing_html.contains("href=\"/\""), "{missing_html}");

    let csrf = csrf(&mut site, &fields);
    let self_forward = format!("csrf={csrf}&folder=inbox&contains=a&forward=ann%40example.test");
    let bad_filter = ask(
        &mut site,
        head("/filter", "POST", &fields),
        self_forward.as_bytes(),
        visit(3),
    );
    assert_eq!(bad_filter.status, 400);
    let bad_filter_html = std::str::from_utf8(bad_filter.body.bytes()).unwrap();
    assert!(
        bad_filter_html.contains("<!doctype html>"),
        "{bad_filter_html}"
    );

    let too_large = site
        .begin(Request {
            length: Some(u64::MAX),
            ..head("/send", "POST", &fields)
        })
        .unwrap_err();
    assert_eq!(too_large.status, 413);
    assert!(
        std::str::from_utf8(too_large.body.bytes())
            .unwrap()
            .contains("<!doctype html>")
    );
}

#[test]
fn favicon_requests_succeed_without_authentication_or_errors() {
    let mut site = pair();
    let unauth = ask(&mut site, head("/favicon.ico", "GET", &[]), &[], visit(1));
    assert_eq!(unauth.status, 204);
    let fields = login(&mut site);
    let auth = ask(
        &mut site,
        head("/favicon.ico", "GET", &fields),
        &[],
        visit(2),
    );
    assert_eq!(auth.status, 204);
}

#[test]
fn attachment_downloads_send_sanitized_filenames() {
    let mut site = pair();
    for (n, name) in [(1, "garden-map.bin"), (2, "../dir/café.txt")] {
        site.send(
            BOB,
            Compose {
                to: ANN.into(),
                subject: format!("File {n}"),
                text: "body".into(),
                attachment: Some(Attachment {
                    name: name.into(),
                    bytes: b"data".to_vec(),
                }),
                ..Compose::default()
            },
            visit(n),
        )
        .unwrap();
        let message = site.give_mail().unwrap();
        site.deliver(ANN, message.bytes).unwrap();
    }
    let fields = login(&mut site);
    let disposition = |reply: &Reply<Bytes>| {
        std::str::from_utf8(
            &reply
                .fields
                .iter()
                .find(|(k, _)| k.eq_ignore_ascii_case("Content-Disposition"))
                .unwrap()
                .1,
        )
        .unwrap()
        .to_owned()
    };

    let ascii = ask(
        &mut site,
        head("/attachment/1/1", "GET", &fields),
        &[],
        visit(4),
    );
    let ascii_cd = disposition(&ascii);
    assert!(
        ascii_cd.contains("filename=\"garden-map.bin\""),
        "{ascii_cd}"
    );

    let unicode = ask(
        &mut site,
        head("/attachment/2/1", "GET", &fields),
        &[],
        visit(5),
    );
    let unicode_cd = disposition(&unicode);
    assert!(!unicode_cd.contains(".."), "{unicode_cd}");
    assert!(!unicode_cd.contains('/'), "{unicode_cd}");
    assert!(
        unicode_cd.contains("filename*=UTF-8''caf%C3%A9.txt"),
        "{unicode_cd}"
    );
}

#[test]
fn multipart_upload_uses_file_header_name_when_send_as_is_blank() {
    let mut site = pair();
    let mut fields = login(&mut site);
    let key = csrf(&mut site, &fields);
    fields[0].1 = b"multipart/form-data; boundary=slice".to_vec();
    let mut body = Vec::new();
    for (name, value) in [
        ("to", BOB),
        ("subject", "Upload"),
        ("text", "See attached"),
        ("filename", ""),
        ("csrf", &key),
    ] {
        body.extend_from_slice(
            format!(
                "--slice\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n{value}\r\n"
            )
            .as_bytes(),
        );
    }
    body.extend_from_slice(
        b"--slice\r\nContent-Disposition: form-data; name=\"file\"; filename=\"dir/quarterly-report.txt\"\r\nContent-Type: text/plain\r\n\r\nhello\r\n--slice--\r\n",
    );
    let sent = ask(&mut site, head("/send", "POST", &fields), &body, visit(3));
    assert_eq!(sent.status, 303);
    let outgoing = site.give_mail().unwrap();
    site.deliver(BOB, outgoing.bytes).unwrap();
    let page = ask(&mut site, head("/message/1", "GET", &fields), &[], visit(4));
    let html = std::str::from_utf8(page.body.bytes()).unwrap();
    assert!(html.contains("Download quarterly-report.txt"), "{html}");
}

#[test]
fn search_and_folder_controls_have_labels() {
    let mut site = pair();
    site.deliver(ANN, NOTE.into()).unwrap();
    let fields = login(&mut site);

    for path in ["/", "/filters", "/message/1"] {
        let page = ask(&mut site, head(path, "GET", &fields), &[], visit(2));
        let html = std::str::from_utf8(page.body.bytes()).unwrap();
        assert!(
            html.contains("<label") && html.contains("<input type=\"search\""),
            "{path}: {html}"
        );
        let search_pos = html.find("<input type=\"search\"").unwrap();
        let before_search = &html[..search_pos];
        assert!(
            before_search
                .rfind("<label")
                .is_some_and(|open| !before_search[open..].contains("</label>")),
            "{path}: search input is outside <label>"
        );
        if path != "/" {
            let select_pos = html.find("<select name=\"folder\"").unwrap();
            let before_select = &html[..select_pos];
            assert!(
                before_select
                    .rfind("<label")
                    .is_some_and(|open| !before_select[open..].contains("</label>")),
                "{path}: folder select is outside <label>"
            );
        }
    }
}

#[test]
fn reply_form_avoids_duplicate_prefix_and_uses_recipient_for_sent_mail() {
    let mut site = pair();
    site.send(
        ANN,
        Compose {
            to: BOB.into(),
            subject: "Re: Seeds".into(),
            text: "Checking in".into(),
            ..Compose::default()
        },
        visit(1),
    )
    .unwrap();
    let fields = login(&mut site);
    let page = ask(&mut site, head("/message/1", "GET", &fields), &[], visit(2));
    let html = std::str::from_utf8(page.body.bytes()).unwrap();
    assert!(
        html.contains(&format!(r#"name="to" value="{BOB}""#)),
        "{html}"
    );
    assert!(
        html.contains(r#"name="subject" value="Re: Seeds""#),
        "{html}"
    );
    assert!(!html.contains("Re: Re:"), "{html}");
}

#[test]
fn opening_a_conversation_marks_every_displayed_message_read() {
    let mut site = pair();
    let first = b"From: bob@example.test\r\nSubject: Thread\r\nMessage-ID: <m1@example.test>\r\n\r\nFirst\r\n";
    let second = b"From: bob@example.test\r\nSubject: Re: Thread\r\nMessage-ID: <m2@example.test>\r\nIn-Reply-To: <m1@example.test>\r\nReferences: <m1@example.test>\r\n\r\nSecond\r\n";
    let u1 = site.deliver(ANN, first.to_vec()).unwrap();
    let u2 = site.deliver(ANN, second.to_vec()).unwrap();
    let fields = login(&mut site);

    let peek = ask(
        &mut site,
        head(&format!("/message/{u1}"), "HEAD", &fields),
        &[],
        visit(2),
    );
    assert_eq!(peek.status, 200);
    assert!(!site.letter(ANN, u1).unwrap().seen);
    assert!(!site.letter(ANN, u2).unwrap().seen);

    let read = ask(
        &mut site,
        head(&format!("/message/{u1}"), "GET", &fields),
        &[],
        visit(3),
    );
    assert_eq!(read.status, 200);
    assert!(site.letter(ANN, u1).unwrap().seen);
    assert!(site.letter(ANN, u2).unwrap().seen);
}
