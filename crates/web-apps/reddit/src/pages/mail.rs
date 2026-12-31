//! The mail of the moderators.

use super::Page;
use super::moderation::username;
use super::parts::{button, empty, form, icon, menu, sheet, tabs};
use super::words::{ago, counted, date, short};
use crate::mail::{Folder, MUTES, Recent, conversation_id, must_read};
use crate::{Community, Conversation, Entry, Id, Mail, Message, Mistake, Permit, Step, Voice, api};
use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use fictionet_web_app_common::escape;

impl Page<'_> {
    /// The page at `path` in the mail of the communities of the reader.
    pub(super) fn mail(&self, path: &[&str]) -> Result<String, Mistake> {
        must_read(self.site, self.reader)?;
        match *path {
            [] => self.folder("all"),
            ["create"] => Ok(self.write_to_user()),
            [folder] => self.folder(folder),
            [folder, id] => {
                Folder::read(folder)?;
                let id = conversation_id(id);
                let id = id.ok_or_else(|| Mistake::missing("there is no such conversation"))?;
                self.conversation(folder, self.site.mail(self.reader, id)?)
            }
            _ => Err(Mistake::missing("the mail has no such page")),
        }
    }

    /// The frame of every page of the mail: `main` below its folders, of which
    /// `chosen` is one.
    fn mail_frame(&self, title: &str, chosen: &str, main: &str, aside: &str) -> String {
        let folders = Folder::ALL.map(|(folder, name)| {
            let title = match folder {
                Folder::All => "All",
                Folder::New => "New",
                Folder::InProgress => "In progress",
                Folder::Archived => "Archived",
                Folder::Highlighted => "Highlighted",
                Folder::Discussions => "Mod Discussions",
                Folder::Notifications => "Notifications",
            };
            let title = match self.site.new_mail(self.reader, folder) {
                0 => title.to_owned(),
                new => format!("{title} <span class=\"new\">{new}</span>"),
            };
            (title, format!("/mail/{name}"), name == chosen)
        });
        let folders = folders.each_ref();
        let folders = folders.map(|(title, path, here)| (title.as_str(), path.clone(), *here));
        let main = format!(
            "<div class=\"heading\"><h1>Mod Mail</h1>\
             <a class=\"button primary\" href=\"/mail/create\">{}New Message</a></div>\
             <div class=\"tools\">{}</div>{main}",
            icon("plus"),
            tabs(&folders)
        );
        self.whole(title, &main, aside)
    }

    /// The conversations in the folder `name`.
    fn folder(&self, name: &str) -> Result<String, Mistake> {
        let mut query = self.url.query.clone();
        query.0.insert("state".to_owned(), name.to_owned());
        let all = api::conversations(self.site, self.reader, &query)?;
        let rows = all.iter().map(|its| self.mail_row(name, its));
        let rows = if all.is_empty() {
            empty("No mail here", "<p>You are all caught up.</p>")
        } else {
            format!("<div class=\"mails\">{}</div>", rows.collect::<String>())
        };
        let main = self.mail_of(query.get("entity")) + &rows;
        Ok(self.mail_frame("Mod Mail - Reddit", name, &main, ""))
    }

    /// The choice among the communities whose mail the reader reads, of which
    /// `chosen` is one. There is none with only one.
    fn mail_of(&self, chosen: &str) -> String {
        let names: Vec<_> = self.site.mailed(self.reader).map(|c| &c.name).collect();
        if names.len() < 2 {
            return String::new();
        }
        let names = names.into_iter().map(|name| (format!("r/{name}"), name));
        let all = [("All communities".to_owned(), "")];
        let names = names.map(|(title, name)| (title, name.as_str()));
        let links: Vec<_> = all.into_iter().chain(names).collect();
        let links: Vec<_> = links
            .iter()
            .map(|(title, name)| {
                let here = name.eq_ignore_ascii_case(chosen);
                (title.as_str(), self.here(&[("entity", name)]), here)
            })
            .collect();
        format!("<div class=\"sort\">{}</div>", menu("Communities", &links))
    }

    /// `its` in the list of `folder`.
    fn mail_row(&self, folder: &str, its: &Conversation) -> String {
        let new = if its.unread.contains(self.reader) {
            " class=\"unread\""
        } else {
            ""
        };
        let who = its.participant.as_ref();
        let who = who.map_or_else(
            || self.badge(&its.community) + "<span>Moderators</span>",
            |name| self.face(name) + "<span>" + &escape(name) + "</span>",
        );
        let count = self.site.letters(its).count();
        let last = self.site.letters(its).next_back();
        let last = last.map_or_else(
            || (String::new(), String::new()),
            |(last, _)| (escape(&short(&last.text)), self.age(last.created, ago)),
        );
        let mark = if its.highlighted {
            "<strong class=\"mark\">Highlighted</strong>"
        } else {
            ""
        };
        format!(
            "<a href=\"/mail/{folder}/{}\"{new}><p class=\"credit\"><span class=\"name\">{who}\
             </span>r/{}<span class=\"dot\"></span>{}{mark}{}</p>\
             <h2>{}</h2><p class=\"weak\">{}</p></a>",
            its.id.short(),
            its.community,
            counted(count as i64, "message") + "<span class=\"dot\"></span>",
            last.1,
            escape(&its.subject),
            last.0
        )
    }

    /// `its`, as the folder `folder` leads to it.
    fn conversation(&self, folder: &str, its: &Conversation) -> Result<String, Mistake> {
        let community = self.site.community(&its.community)?;
        let entries = its.entries.iter().map(|entry| match entry {
            Entry::Message(id) => {
                let message = self.site.message(*id);
                let message = message.and_then(|message| Some((message, message.mail?)));
                message.map_or_else(String::new, |(message, mail)| {
                    self.letter(community, message, mail)
                })
            }
            Entry::Step { by, time, step } => {
                let who = match its.participant.as_ref() {
                    Some(name) => format!("u/{}", escape(name)),
                    None => "the user".to_owned(),
                };
                let did = match step {
                    Step::Highlight => "highlighted this conversation".to_owned(),
                    Step::Unhighlight => "removed the highlight".to_owned(),
                    Step::Archive => "archived this conversation".to_owned(),
                    Step::Unarchive => "unarchived this conversation".to_owned(),
                    Step::Mute => format!("muted {who}"),
                    Step::Unmute => format!("unmuted {who}"),
                };
                let age = self.age(*time, ago);
                format!("<p class=\"step weak\">{} {did} {age}</p>", escape(by))
            }
        });
        let action = |on: bool, words: [(&str, &str); 2]| {
            let (action, words) = words[usize::from(on)];
            button(
                &mail_path(its.id, action),
                &[("back", &self.here(&[]))],
                words,
            )
        };
        let archive = [("archive", "Archive"), ("unarchive", "Unarchive")];
        let highlight = [
            ("highlight", "Highlight"),
            ("unhighlight", "Remove Highlight"),
        ];
        let main = format!(
            "<h1 class=\"plain subject\">{}</h1><div class=\"acts\">{}{}{}</div>\
             <div class=\"mails\">{}</div>{}",
            escape(&its.subject),
            action(its.archived, archive),
            action(its.highlighted, highlight),
            self.muting(community, its),
            entries.collect::<String>(),
            self.mail_reply(its)
        );
        let aside = self.correspondent(community, its);
        let title = format!("{} - Mod Mail", its.subject);
        Ok(self.mail_frame(&title, folder, &main, &aside))
    }

    /// The message `its`, which is `mail` of `community`.
    fn letter(&self, community: &Community, its: &Message, mail: Mail) -> String {
        let (class, said) = match mail.voice {
            None => ("", String::new()),
            Some(Voice::Own) => ("", "<span class=\"moderator\">MOD</span>".to_owned()),
            Some(Voice::Community) => ("", format!("as r/{}", community.name)),
            Some(Voice::Note) => (" note", "Private Moderator Note".to_owned()),
        };
        format!(
            "<article class=\"wrote{class}\" id=\"{}\"><div class=\"credit\">{}{}{said}\
             <span class=\"dot\"></span>{}</div><div class=\"text\">{}</div></article>",
            its.id,
            self.person(&its.from),
            self.chip(&community.name, &its.from),
            self.age(its.created, ago),
            self.markdown(&its.text)
        )
    }

    /// The form to say something in `its`. Its buttons are the ways to say it.
    fn mail_reply(&self, its: &Conversation) -> String {
        let ways = if its.participant.is_some() {
            format!(
                "<button class=\"button\" name=\"isInternal\" value=\"true\">Private Note</button>\
                 <button class=\"button\" name=\"isAuthorHidden\" value=\"true\">Reply as r/{}\
                 </button><button class=\"button primary\">Reply</button>",
                its.community
            )
        } else {
            "<button class=\"button primary\">Reply</button>".to_owned()
        };
        let content = format!(
            "<label>Reply<textarea name=\"body\" rows=\"4\" maxlength=\"10000\" required>\
             </textarea></label><div class=\"end\">{ways}</div>"
        );
        let back = self.here(&[]);
        form(
            "sheet",
            &mail_path(its.id, ""),
            &[("back", &back)],
            &content,
        )
    }

    /// The buttons that mute the user of `its`, or let it write again.
    fn muting(&self, community: &Community, its: &Conversation) -> String {
        let Some(user) = its.participant.as_ref() else {
            return String::new();
        };
        if !community.lets(self.reader, Permit::Access) || community.is_moderator(user) {
            return String::new();
        }
        let back = self.here(&[]);
        let hidden = [("back", &*back)];
        if community.is_muted(user, self.now) {
            return button(&mail_path(its.id, "unmute"), &hidden, "Unmute");
        }
        let lengths = MUTES.map(|hours| {
            let days = hours / 24;
            format!("<button name=\"num_hours\" value=\"{hours}\">{days} days</button>")
        });
        format!(
            "<details class=\"menu\"><summary class=\"button\">Mute{}</summary><nav>{}</nav>\
             </details>",
            icon("chevron"),
            form("", &mail_path(its.id, "mute"), &hidden, &lengths.concat())
        )
    }

    /// The user whom `its` is with, next to the conversation.
    fn correspondent(&self, community: &Community, its: &Conversation) -> String {
        let user = its.participant.as_ref();
        let Some(user) = user.and_then(|name| self.site.user(name).ok()) else {
            return self.community_card(community);
        };
        let (posts, comments) = self.site.karma(user);
        let mut state = Vec::new();
        if community.banned.contains(&user.name) {
            state.push("Banned".to_owned());
        }
        if community.is_muted(&user.name, self.now) {
            let until = community.muted.get(&user.name);
            state.extend(until.map(|until| format!("Muted until {}", date(*until))));
        }
        let state = state
            .iter()
            .map(|state| format!("<p class=\"weak\">{state}</p>"));
        let recent = Recent::of(self.site, community, user);
        let link = |path: String, words: &str| {
            format!("<li><a href=\"{path}\">{}</a></li>", escape(words))
        };
        let posts_list = recent.posts.iter();
        let posts_list = posts_list.map(|post| link(self.site.path(post.id), &post.title));
        let comments_list = recent.comments.iter();
        let comments_list = comments_list.map(|its| link(self.site.path(its.id), &its.text));
        let others = recent
            .conversations
            .iter()
            .filter(|other| other.id != its.id);
        let others = others.map(|its| link(self.site.path(its.id), &its.subject));
        let part = |title: &str, links: String| {
            if links.is_empty() {
                String::new()
            } else {
                format!("<hr><h3>{title}</h3><ul class=\"recent\">{links}</ul>")
            }
        };
        format!(
            "<section class=\"card\"><p>{}</p><p class=\"weak\">{}, since {}</p>{}{}{}{}</section>",
            self.person(&user.name),
            counted(posts + comments, "karma").trim_end_matches('s'),
            date(self.site.date_at(self.now, user.created)),
            state.collect::<String>(),
            part("Recent posts", posts_list.collect()),
            part("Recent comments", comments_list.collect()),
            part("Other conversations", others.collect())
        )
    }

    /// The form to write to a user as a moderator, or to the other moderators.
    fn write_to_user(&self) -> String {
        let query = &self.url.query;
        let names = self.site.mailed(self.reader).map(|community| {
            let name = &community.name;
            format!("<option value=\"{name}\">r/{name}</option>")
        });
        let to = username("to", "To").replace(" required", "");
        let fields = format!(
            "<label class=\"choose\"><span>From</span><select name=\"srName\" required>{}</select>\
             </label>{to}<p class=\"weak\">Without a user only the moderators see it.</p>\
             <label>Subject<input name=\"subject\" value=\"{}\" maxlength=\"100\" \
             autocomplete=\"off\" required></label>\
             <label>Message<textarea name=\"body\" rows=\"8\" maxlength=\"10000\" required>\
             </textarea></label>",
            names.collect::<String>(),
            escape(query.get("subject"))
        );
        let hidden = [("isAuthorHidden", "true")];
        let main = sheet(api::MAIL, &hidden, &fields, "Send");
        self.mail_frame("New message - Mod Mail", "", &main, "")
    }

    /// Who sent the message `its` or whom it is for, whichever the reader is not.
    pub(super) fn other_of(&self, its: &Message) -> String {
        let community = || {
            let mail = its.mail.as_ref();
            let conversation = mail.and_then(|mail| self.site.conversation(mail.conversation));
            conversation.map_or_else(String::new, |conversation| {
                let name = &conversation.community;
                format!(
                    "<a class=\"name\" href=\"/r/{name}/\">{}<span>r/{name}</span></a>",
                    self.badge(name)
                )
            })
        };
        let voice = its.mail.and_then(|mail| mail.voice);
        if its.from == self.reader {
            let to = its.to.as_ref();
            return format!("to {}", to.map_or_else(community, |name| self.person(name)));
        }
        match voice {
            None => format!("from {}", self.person(&its.from)),
            Some(Voice::Community) => format!("from {}", community()),
            Some(_) => format!("from {} via {}", self.person(&its.from), community()),
        }
    }
}

/// The path of the form that does `action` with the conversation `id`.
fn mail_path(id: Id, action: &str) -> String {
    let id = id.short();
    if action.is_empty() {
        format!("{}/{id}", api::MAIL)
    } else {
        format!("{}/{id}/{action}", api::MAIL)
    }
}
