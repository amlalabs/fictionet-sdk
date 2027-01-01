//! Two sites exchanging messages over two SMTP engines.
use fictionet_core::Time;
use fictionet_engine_smtp::{
    Command, Config, Credentials, Decision, Event, Limits, Mail, Message, Outcome, Recipient, Role,
    Smtp, Stage, Transfer,
};
use fictionet_interface_byte_stream::{Command as Down, Event as Up};
use fictionet_interface_http::Visit;
use fictionet_proto_message::{Limits as MimeLimits, Message as Mime};
use fictionet_web_app_webmail::{Attachment, Compose, Filter, Folder, Webmail};
use std::collections::VecDeque;

const ALICE: &str = "alice@first.test";
const BOB: &str = "bob@second.test";
const NOW: Time = Time::from_micros(9_000_000);

fn site(user: &str) -> Webmail {
    let mut site = Webmail::default();
    site.add_account(user, "book").unwrap();
    site
}

fn visit(n: u8) -> Visit<'static> {
    Visit {
        unix_seconds: 1_735_590_000 + i64::from(n),
        random: [n; 32],
        user: None,
    }
}

// Pipelined MAIL and RCPT can cross their replies while both peers are
// still writing. The two streams buffer those bytes independently.
fn wire(from: &mut Smtp, to: &mut Smtp, pending: &mut VecDeque<Up<Vec<u8>>>) -> bool {
    let sent = if let Some(Down::Write { span }) = from.give_below() {
        pending.push_back(Up::Data { span });
        true
    } else {
        false
    };
    if to.room_below()
        && let Some(input) = pending.pop_front()
    {
        to.take_below(NOW, input).unwrap();
        return true;
    }
    sent
}

fn exchange(
    site: &mut Webmail,
    message: Message,
    transfer: Transfer,
    segment: usize,
) -> Vec<Outcome> {
    let endpoint = |role, path: &str| {
        let config = Config {
            name: path.split_once('@').unwrap().1.into(),
            limits: Limits {
                segment,
                ..Limits::default()
            },
            ..Config::default()
        };
        Smtp::new(NOW, role, config).unwrap()
    };
    let mut client = endpoint(Role::Client, &message.mail.from);
    let mut server = endpoint(Role::Server, &message.recipients[0].to);
    let mut send = Some(Command::Send(Box::new(message), transfer));
    let mut outgoing = VecDeque::new();
    let mut replies = VecDeque::new();
    loop {
        let mut progress = client.step(NOW);
        progress |= server.step(NOW);
        if let Some(event) = client.give_above() {
            match event {
                Event::Ready(_) => client.take_above(NOW, send.take().unwrap()).unwrap(),
                Event::Results(results) => return results,
                _ => panic!("Unexpected client event"),
            }
            progress = true;
        }
        if let Some(event) = server.give_above() {
            let answer = site.smtp(event).expect("SMTP question");
            server.take_above(NOW, answer).unwrap();
            progress = true;
        }
        progress |= wire(&mut client, &mut server, &mut outgoing);
        progress |= wire(&mut server, &mut client, &mut replies);
        assert!(progress, "SMTP transaction stalled");
    }
}

pub fn deliver(site: &mut Webmail, m: Message, transfer: Transfer, split: usize) {
    let results = exchange(site, m, transfer, split);
    assert_eq!(results.len(), 1);
    assert_eq!(results[0].stage, Stage::Message);
    assert_eq!(results[0].reply.as_ref().unwrap().code, 250);
}

#[test]
fn mail_and_reply_cross_sites_and_stay_in_one_thread() {
    let mut first = site(ALICE);
    let mut second = site(BOB);
    let compose = Compose {
        to: BOB.into(),
        subject: "A page".into(),
        text: "Notes\n.\n..footnotes".into(),
        attachment: Some(Attachment {
            name: "page.bin".into(),
            bytes: vec![0, 255, 46],
        }),
        ..Compose::default()
    };
    let sent = first.send(ALICE, compose, visit(1)).unwrap();
    let mut copy = first.clone();
    let outgoing = first.give_mail().unwrap();
    assert!(first.give_mail().is_none());
    assert_eq!(outgoing.mail.from, ALICE);
    assert_eq!(outgoing.recipients[0].to, BOB);
    let saved = first.letter(ALICE, sent).unwrap();
    assert_eq!(saved.folder, Folder::Sent);
    assert_eq!(saved.raw.as_ref(), outgoing.bytes);
    let same = copy.give_mail().unwrap();
    assert_eq!(same, outgoing);
    let mut other = second.clone();
    deliver(&mut second, outgoing, Transfer::Data, 1);
    deliver(&mut other, same, Transfer::Chunks(37), 11);
    assert!(second.inbox(BOB).eq(other.inbox(BOB)));
    let letter = second.inbox(BOB).next().unwrap();
    assert_eq!(letter.raw, saved.raw);
    let mail = Mime::parse(letter.raw.as_ref(), MimeLimits::default()).unwrap();
    assert_eq!(mail.field("From").unwrap().unfolded(), ALICE);
    assert_eq!(mail.field("To").unwrap().unfolded(), BOB);
    assert_eq!(mail.field("Subject").unwrap().unfolded(), "A page");
    assert_eq!(
        mail.parts[0].decoded().unwrap(),
        b"Notes\r\n.\r\n..footnotes\r\n"
    );
    assert_eq!(mail.parts[1].filename(), Some("page.bin"));
    assert_eq!(mail.parts[1].decoded().unwrap(), [0, 255, 46]);
    let id = letter.id.clone().unwrap();
    let parent = letter.uid;
    let reply = Compose {
        to: ALICE.into(),
        subject: "Re: A page".into(),
        text: "Received".into(),
        reply_to: Some(parent),
        ..Compose::default()
    };
    let replied = second.send(BOB, reply, visit(2)).unwrap();
    deliver(&mut first, second.give_mail().unwrap(), Transfer::Data, 3);
    let answer = first.inbox(ALICE).next().unwrap();
    assert_eq!(answer.raw, second.letter(BOB, replied).unwrap().raw);
    assert_eq!(answer.references, std::slice::from_ref(&id));
    let mail = Mime::parse(answer.raw.as_ref(), MimeLimits::default()).unwrap();
    assert_eq!(
        mail.field("In-Reply-To").unwrap().unfolded(),
        format!("<{id}>")
    );
    assert_eq!(
        mail.field("References").unwrap().unfolded(),
        format!("<{id}>")
    );
    assert_eq!(first.thread(ALICE, sent).count(), 2);
    assert_eq!(second.thread(BOB, parent).count(), 2);
    assert_eq!(copy.inbox(ALICE).count(), 0);
    assert_eq!(other.thread(BOB, parent).count(), 1);
}

pub fn envelope(addresses: &[&str]) -> Message {
    Message {
        mail: Mail {
            from: ALICE.into(),
            ..Mail::default()
        },
        recipients: addresses
            .iter()
            .map(|&to| Recipient {
                to: to.into(),
                ..Recipient::default()
            })
            .collect(),
        bytes:
            b"From: alice@first.test\r\nTo: elsewhere@third.test\r\nSubject: A page\r\n\r\nText\r\n"
                .to_vec(),
    }
}

#[test]
fn only_the_local_envelope_recipients_get_mail_and_each_gets_one_copy() {
    let mut second = site(BOB);
    let cat = "cat@second.test";
    second.add_account(cat, "cat").unwrap();
    let message = envelope(&[BOB, ALICE, "BOB@second.test", cat]);
    let results = exchange(&mut second, message, Transfer::Data, 5);
    assert_eq!(results.len(), 4);
    let codes: Vec<_> = results
        .iter()
        .map(|r| r.reply.as_ref().unwrap().code)
        .collect();
    assert_eq!(codes, [250, 550, 250, 250]);
    assert_eq!(results[1].stage, Stage::Recipient);
    assert_eq!(second.inbox(BOB).count(), 1);
    assert_eq!(second.inbox(cat).count(), 1);
    assert!(second.give_mail().is_none());
}

#[test]
fn a_rejected_transaction_leaves_no_letter_or_forward() {
    let mut second = site(BOB);
    second
        .add_filter(
            BOB,
            Filter {
                contains: "page".into(),
                folder: Folder::Inbox,
                forward: Some(ALICE.into()),
            },
        )
        .unwrap();
    for recipients in [&[BOB, ALICE][..], &[]] {
        assert!(matches!(second.smtp(Event::Message(envelope(recipients))),
            Some(Command::Decide(Decision::Reject(r))) if r.code == 550));
    }
    let mut oversized = envelope(&[BOB]);
    oversized.bytes = format!(
        "Subject: {}\r\n\r\nText\r\n",
        "x".repeat(MimeLimits::default().line)
    )
    .into_bytes();
    assert!(matches!(second.smtp(Event::Message(oversized)),
        Some(Command::Decide(Decision::Reject(r))) if r.code == 554));
    assert_eq!(second.inbox(BOB).count(), 0);
    assert!(second.give_mail().is_none());
    let message = envelope(&[BOB, "Bob@second.test"]);
    assert!(matches!(
        second.smtp(Event::Message(message)),
        Some(Command::Decide(Decision::Accept))
    ));
    assert_eq!(second.inbox(BOB).next().unwrap().uid, 1);
    assert_eq!(second.give_mail().unwrap().recipients[0].to, ALICE);
    assert!(second.give_mail().is_none());
}

#[test]
fn a_password_is_valid_only_for_its_own_account() {
    let mut second = site(BOB);
    let verify = |password: &str, authorization: &str| {
        Event::Verify(Credentials {
            username: BOB.into(),
            password: password.into(),
            authorization: authorization.into(),
        })
    };
    assert!(matches!(
        second.smtp(verify("book", "")),
        Some(Command::Verified(true))
    ));
    assert!(matches!(
        second.smtp(verify("book", ALICE)),
        Some(Command::Verified(false))
    ));
    assert!(matches!(
        second.smtp(verify("wrong", BOB)),
        Some(Command::Verified(false))
    ));
}
