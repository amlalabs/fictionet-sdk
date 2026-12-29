//! What moderators look at, and how others tell them.

use super::Page;
use super::markdown::item;
use super::parts::{button, group, hidden, radio, sheet, tabs, tick};
use super::wiki::modes;
use super::words::{capital, counted, escape};
use crate::act::nothing_named;
use crate::api::reasons;
use crate::find::Listing;
use crate::{Changes, Community, CommunityKind, Id, Mistake, Permit, Permits};
use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

/// What can be wrong with something in any community.
const RULES: [&str; 6] = [
    "Harassment",
    "Threatening violence",
    "Hate",
    "Sharing personal information",
    "Impersonation",
    "Spam",
];

impl Page<'_> {
    /// Why `id` waits for a moderator, or that it was removed, with the buttons
    /// to decide about it. Only moderators are shown it.
    pub(super) fn judgement(&self, id: Id, changes: &Changes) -> String {
        let waits = changes.removed || !changes.reports.is_empty();
        if !waits || changes.deleted || !self.site.may_moderate(self.reader, id, Permit::Posts) {
            return String::new();
        }
        let reasons = reasons(changes).into_iter();
        let reasons = reasons.map(|(reason, count)| format!("{count}: {}", escape(reason)));
        let reasons = reasons.collect::<Vec<_>>().join(" • ");
        let (heading, remove) = if changes.removed {
            (
                "<span class=\"removed\">Removed</span>".to_owned(),
                String::new(),
            )
        } else {
            let count = counted(changes.reports.len() as i64, "report");
            let remove = self.choice(id, "remove", &[], "Remove");
            (format!("<strong>{count}</strong>"), remove)
        };
        let approve = self.choice(id, "approve", &[], "Approve");
        format!("<div class=\"judgement\"><p>{heading} {reasons}</p>{approve}{remove}</div>")
    }

    /// What was reported in `community`, or what was removed.
    pub(super) fn queue(&self, community: &Community, list: &Listing<'_>) -> String {
        let removed = self.url.path.last().is_some_and(|part| part == "spam");
        let empty = if removed {
            "<h2>Nothing has been removed</h2>"
        } else {
            "<h2>Queue is clean</h2><p>Kitteh is pleased.</p>"
        };
        let list = self.list(list, true, empty);
        let main = format!("<div class=\"feed\">{list}</div>");
        self.tool(community, "Queue", &main)
    }

    /// The pages of the tools that the reader has as a moderator of `community`:
    /// what they are called, and where they are.
    pub(super) fn tools(&self, community: &Community) -> Vec<(&'static str, &'static str)> {
        let pages = [
            ("Needs Review", "modqueue", Some(Permit::Posts)),
            ("Removed", "spam", Some(Permit::Posts)),
            ("Banned", "banned", Some(Permit::Access)),
            ("Muted", "muted", Some(Permit::Access)),
            ("Approved", "contributors", Some(Permit::Access)),
            ("Moderators", "moderators", None),
            ("Settings", "edit", Some(Permit::Config)),
        ];
        let pages = pages.into_iter().filter(|(.., permit)| match permit {
            Some(permit) => community.lets(self.reader, *permit),
            None => community.is_moderator(self.reader),
        });
        pages.map(|(title, page, _)| (title, page)).collect()
    }

    /// The page `title` of the tools of `community`, with `main` below its tabs.
    fn tool(&self, community: &Community, title: &str, main: &str) -> String {
        let main = format!(
            "<h1 class=\"plain\">{title}</h1>{}{main}",
            self.tool_tabs(community)
        );
        let title = format!("{title} : r/{}", community.name);
        self.whole(&title, &main, &self.community_card(community))
    }

    /// The same as tabs, of which this page is one.
    fn tool_tabs(&self, community: &Community) -> String {
        let tools = self.tools(community);
        if tools.is_empty() {
            return String::new();
        }
        let here = self.url.path.last().map_or("", String::as_str);
        let here = if here == "reports" { "modqueue" } else { here };
        let name = &community.name;
        let tools = tools.into_iter();
        let tools =
            tools.map(|(title, page)| (title, format!("/r/{name}/about/{page}"), page == here));
        let tabs = tabs(&tools.collect::<Vec<_>>());
        format!("<div class=\"tools\">{tabs}</div>")
    }

    /// The button called `word` that does `action` in `community` to `user`, as
    /// one of its `kind`, and comes back to this page.
    fn about_user(
        &self,
        community: &Community,
        (action, kind): (&str, &str),
        user: &str,
        word: &str,
    ) -> String {
        let hidden = [
            ("r", &*community.name),
            ("type", kind),
            ("name", user),
            ("back", &self.here(&[])),
        ];
        button(action, &hidden, word)
    }

    /// The form to name a user who becomes one of the `kind` of `community`,
    /// with `more` to say.
    fn name_user(&self, community: &Community, kind: &str, words: [&str; 2], more: &str) -> String {
        let [label, button] = words;
        let hidden = [
            ("r", &*community.name),
            ("type", kind),
            ("back", &self.here(&[])),
        ];
        let fields = username("name", label) + more;
        sheet("friend", &hidden, &fields, button)
    }

    /// `user` in a list of people, with what is `said` of it and `buttons`.
    pub(super) fn row(&self, user: &str, said: &str, buttons: &str) -> String {
        let said = if said.is_empty() {
            String::new()
        } else {
            format!("<span class=\"weak\">{said}</span>")
        };
        format!(
            "<li><p class=\"credit\">{}{said}</p>{buttons}</li>",
            self.person(user)
        )
    }

    /// The users in the list `part` of `community`, by the name of its page.
    pub(super) fn listed(&self, community: &Community, part: &str) -> String {
        let (title, users, kind, words, remove, empty) = match part {
            "banned" => (
                "Banned users",
                community.banned.iter().collect(),
                "banned",
                ["Ban a user", "Ban"],
                "Unban",
                "No one is banned",
            ),
            "muted" => (
                "Muted users",
                community.muted_at(self.now),
                "muted",
                ["Mute a user for 3 days", "Mute"],
                "Unmute",
                "No one is muted",
            ),
            _ => (
                "Approved users",
                community.contributors.iter().collect(),
                "contributor",
                ["Approve a user", "Approve"],
                "Remove",
                "No one is approved",
            ),
        };
        let rows = users.iter().map(|user| {
            let button = self.about_user(community, ("unfriend", kind), user, remove);
            self.row(user, "", &button)
        });
        let rows = if users.is_empty() {
            super::parts::empty(empty, "")
        } else {
            format!("<ul class=\"people\">{}</ul>", rows.collect::<String>())
        };
        let form = self.name_user(community, kind, words, "");
        self.tool(community, title, &(rows + &form))
    }

    /// Who the moderators of `community` are. One of them who may do everything
    /// can ask others to be one, and who was asked can accept.
    pub(super) fn moderators(&self, community: &Community) -> String {
        let name = &community.name;
        let place = |user: &str| {
            let mut moderators = community.moderators.iter();
            moderators.position(|its| its.name == user)
        };
        let mine = place(self.reader);
        let leads = community
            .moderator(self.reader)
            .is_some_and(|me| me.permits.is_none());
        let moderators = community.moderators.iter().enumerate().map(|(place, its)| {
            let button = |word| {
                let what = ("unfriend", "moderator");
                self.about_user(community, what, &its.name, word)
            };
            let buttons = match mine {
                Some(mine) if mine == place => button("Leave"),
                Some(mine) if mine < place && leads => {
                    self.permitting(community, &its.name, &its.permits) + &button("Remove")
                }
                _ => String::new(),
            };
            self.row(&its.name, &said(&its.permits), &buttons)
        });
        let moderators = moderators.collect::<String>();
        let more = if leads {
            let invited = community.invited.iter().map(|(user, permits)| {
                let what = ("unfriend", "moderator_invite");
                let cancel = self.about_user(community, what, user, "Cancel");
                let change = self.permitting(community, user, permits);
                self.row(user, &said(permits), &(change + &cancel))
            });
            let invited = invited.collect::<String>();
            let invited = if invited.is_empty() {
                invited
            } else {
                format!("<h2>Invited</h2><ul class=\"people\">{invited}</ul>")
            };
            let words = ["Invite a moderator", "Invite"];
            let form = self.name_user(community, "moderator_invite", words, &boxes(&None));
            invited + &form
        } else if community.invited.contains_key(self.reader) {
            let what = ("accept_moderator_invite", "");
            let accept = self.about_user(community, what, self.reader, "Accept");
            format!(
                "<div class=\"judgement\"><p>You are invited to become a moderator of \
                 r/{name}.</p>{accept}</div>"
            )
        } else {
            String::new()
        };
        let main = format!("<ul class=\"people\">{moderators}</ul>{more}");
        self.tool(community, "Moderators", &main)
    }

    /// The menu to change the `permits` of `user`.
    fn permitting(&self, community: &Community, user: &str, permits: &Permits) -> String {
        let hidden = [
            ("r", &*community.name),
            ("name", user),
            ("back", &self.here(&[])),
        ];
        format!(
            "<details class=\"menu permits\"><summary class=\"button\">Edit</summary>{}</details>",
            sheet("setpermissions", &hidden, &boxes(permits), "Save")
        )
    }

    /// The form to change what `community` says of itself.
    pub(super) fn settings(&self, community: &Community) -> String {
        let fields = format!(
            "<label>Title<input name=\"title\" value=\"{}\" maxlength=\"100\" \
             autocomplete=\"off\" required></label>\
             <label>Description<textarea name=\"public_description\" rows=\"3\" \
             maxlength=\"500\">\n{}</textarea></label>\
             <label>About and rules<textarea name=\"description\" rows=\"10\" \
             maxlength=\"5120\">\n{}</textarea></label>{}{}",
            escape(&community.title),
            escape(&community.public_description),
            escape(&community.description),
            kinds(community.kind),
            modes(community.wiki.mode)
        );
        let hidden = [
            ("sr", &*community.id.to_string()),
            ("back", &self.site.path(community.id)),
        ];
        let form = sheet("site_admin", &hidden, &fields, "Save");
        self.tool(community, "Community settings", &form)
    }

    /// The form to report the post or comment that `id` names.
    pub(super) fn report(&self, id: &str) -> Result<String, Mistake> {
        let missing = || nothing_named(id);
        let id: Id = id.parse().map_err(|_| missing())?;
        let post = self.site.post_of(id).ok_or_else(missing)?;
        let community = self.site.open_to(self.reader, &post.community)?;
        let rules = community.description.lines().filter_map(item);
        let rules = rules
            .filter(|(numbered, _)| *numbered)
            .map(|(_, rule)| rule);
        let choices = rules.chain(RULES).map(|rule| {
            // A report has at most a hundred characters.
            let rule: String = rule.chars().take(100).collect();
            radio("reason", &rule, false, &escape(&rule))
        });
        let hidden = [
            ("thing_id", &*id.to_string()),
            ("back", &self.site.path(id)),
        ];
        let main = format!(
            "<h1 class=\"plain\">Submit a report</h1><p class=\"weak\">Thanks for looking out for \
             yourself and your fellow redditors by reporting things that break the rules. Let us \
             know what’s happening, and we’ll look into it.</p>{}",
            sheet(
                "report",
                &hidden,
                &choices.collect::<String>(),
                "Submit report"
            )
        );
        Ok(self.whole(
            "Submit a report - Reddit",
            &main,
            &self.community_card(community),
        ))
    }
}

/// The names of permissions as the pages have them. Those of the chats, which
/// are not here, are left out.
const PERMITS: [(Permit, &str); 6] = [
    (Permit::Posts, "Manage Posts & Comments"),
    (Permit::Access, "Manage Users"),
    (Permit::Config, "Manage Settings"),
    (Permit::Flair, "Manage Flair"),
    (Permit::Mail, "Manage Mod Mail"),
    (Permit::Wiki, "Manage Wiki Pages"),
];

/// What is said of a moderator with `permits`.
fn said(permits: &Permits) -> String {
    let Some(permits) = permits else {
        return "Everything".to_owned();
    };
    let names = PERMITS.iter().filter(|(its, _)| permits.contains(its));
    let names: Vec<_> = names
        .map(|(_, name)| name.trim_start_matches("Manage "))
        .collect();
    if names.is_empty() {
        "No permissions".to_owned()
    } else {
        escape(&names.join(", "))
    }
}

/// The boxes to tick for what a moderator may do, of which `permits` are.
fn boxes(permits: &Permits) -> String {
    let each = PERMITS.iter().map(|(permit, words)| {
        let given = permits.as_ref();
        let ticked = given.is_some_and(|given| given.contains(permit));
        tick(permit.name(), ticked, &escape(words))
    });
    let all = tick("all", permits.is_none(), "Everything");
    let fields = hidden(&[("permissions", "-all")]) + &all + &each.collect::<String>();
    group("Permissions", &fields)
}

/// The field `name` for the name of a user.
pub(super) fn username(name: &str, label: &str) -> String {
    format!(
        "<label>{label}<input name=\"{name}\" maxlength=\"22\" autocomplete=\"off\" \
         placeholder=\"Username\" required></label>"
    )
}

/// The choice of who can see a community, which is `chosen` now.
pub(super) fn kinds(chosen: CommunityKind) -> String {
    let words = [
        "Anyone can view, post, and comment",
        "Anyone can view and comment, but only approved users can post",
        "Only approved users can view and take part",
    ];
    let kinds = CommunityKind::ALL.iter().zip(words);
    let kinds = kinds.map(|((kind, name), words)| {
        let words = format!("{}<small>{words}</small>", capital(name));
        radio("type", name, *kind == chosen, &words)
    });
    group("Community type", &kinds.collect::<String>())
}
