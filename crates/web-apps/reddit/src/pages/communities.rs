//! What stands above and beside the posts of a community.

use super::Page;
use super::markdown::rules;
use super::parts::{form, icon, media, members, sheet};
use super::words::{capital, compact, date};
use crate::{Community, CommunityKind, DELETED, Id};
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use fictionet_web_app_common::escape;

impl Page<'_> {
    /// The button to join or leave `community`, which comes back to `id`.
    pub(super) fn join(&self, community: &Community, id: Id) -> String {
        let (action, class, word) = if community.members.contains(self.reader) {
            ("unsub", "", "Joined")
        } else {
            ("sub", " primary", "Join")
        };
        let name = &community.name;
        let button = format!(
            "<button class=\"button{class}\" name=\"action\" value=\"{action}\" \
             aria-label=\"{word} r/{name}\">{word}</button>"
        );
        let hidden = [("sr_name", &**name), ("back", &self.back(id))];
        form("join", "subscribe", &hidden, &button)
    }

    pub(super) fn community_header(&self, community: &Community) -> String {
        let name = &community.name;
        let banner = match &community.banner {
            Some(banner) => format!("<img class=\"banner\" src=\"{}\" alt=\"\">", media(banner)),
            None => format!("<div class=\"banner {}\"></div>", self.community_tint(name)),
        };
        let tools = if community.is_moderator(self.reader) {
            // The first of the pages that this one may see.
            let page = self.tools(community).into_iter().next();
            let page = page.map_or("moderators", |(_, page)| page);
            format!("<a class=\"button\" href=\"/r/{name}/about/{page}\">Mod Tools</a>")
        } else {
            String::new()
        };
        format!(
            "<div class=\"community-header\" id=\"{}\">{banner}\
             <div class=\"row\">{}<div><h1>r/{name}</h1><p class=\"weak\">{}</p></div>\
             <a class=\"button\" href=\"/r/{name}/submit\">{}Create Post</a>{}{tools}</div></div>",
            community.id,
            self.badge(name),
            members(community),
            icon("plus"),
            self.join(community, community.id)
        )
    }

    /// What `community` is, beside its posts. A rule with a longer text opens
    /// to show it.
    pub(super) fn community_card(&self, community: &Community) -> String {
        let name = &community.name;
        let (about, rules) = rules(&community.description);
        let rules = rules.iter().map(|(rule, longer)| {
            let rule = self.marks(rule);
            if longer.is_empty() {
                return format!("<li>{rule}</li>");
            }
            format!(
                "<li><details><summary><span>{rule}</span>{}</summary>\
                 <div class=\"text\">{}</div></details></li>",
                icon("chevron"),
                self.markdown(longer)
            )
        });
        let rules: String = rules.collect();
        let rules = if rules.is_empty() {
            rules
        } else {
            format!("<hr><h3>r/{name} Rules</h3><ol class=\"rules\">{rules}</ol>")
        };
        let wiki = if self.has_wiki(community) {
            format!(
                "<hr><h3>Community Bookmarks</h3>\
                 <a class=\"button\" href=\"/r/{name}/wiki/\">Wiki</a>"
            )
        } else {
            String::new()
        };
        let sign = match community.kind {
            CommunityKind::Public => "globe",
            CommunityKind::Restricted => "eye",
            CommunityKind::Private => "lock",
        };
        let moderators = community.moderators.iter().map(|its| {
            let name = self.person(&its.name);
            format!("<p class=\"credit\">{name}</p>")
        });
        format!(
            "<section class=\"card\"><h2><a href=\"/r/{name}/\">{}</a></h2><p>{}</p>\
             <div class=\"text\">{}</div><p class=\"fact\">{}Created {}</p>\
             <p class=\"fact\">{}{}</p>{}{}{wiki}{rules}<hr><h3>Moderators</h3>{}\
             <a class=\"button\" href=\"/message/compose?to=r/{name}\">{}Message Mods</a></section>",
            escape(&community.title),
            escape(&community.public_description),
            self.markdown(&about.join("\n")),
            icon("cake"),
            date(community.created),
            icon(sign),
            capital(community.kind.name()),
            self.numbers(community),
            self.own_flair(community),
            moderators.collect::<String>(),
            icon("inbox"),
        )
    }

    /// How many visited `community` in the last seven days, and how many posts
    /// and comments were written there.
    fn numbers(&self, community: &Community) -> String {
        let week = self.now.saturating_sub(7 * 24 * 3600);
        let posts = self.site.posts.iter().filter(|post| {
            let inside = post.community == community.name;
            inside && post.created > week
        });
        let comments = self.site.comments.iter().filter(|comment| {
            let post = self.site.post(comment.post);
            comment.created > week && post.is_some_and(|post| post.community == community.name)
        });
        let authors = posts.map(|post| &post.author);
        let authors = authors.chain(comments.map(|comment| &comment.author));
        let authors: Vec<_> = authors.collect();
        let writers: BTreeSet<_> = authors.iter().filter(|name| **name != DELETED).collect();
        let visitors = community.weekly_visitors as usize + writers.len();
        format!(
            "<dl class=\"numbers\"><div><dt>{}</dt><dd>Weekly visitors</dd></div>\
             <div><dt>{}</dt><dd>Weekly contributions</dd></div></dl>",
            compact(visitors as i64),
            compact(authors.len() as i64)
        )
    }

    /// The label that the reader has in `community`, to change.
    fn own_flair(&self, community: &Community) -> String {
        if self.site.user(self.reader).is_err() {
            return String::new();
        }
        let flair = community.flairs.get(self.reader);
        let field = format!(
            "<label>Your flair<input name=\"text\" value=\"{}\" maxlength=\"64\" \
             autocomplete=\"off\"></label>",
            flair.map_or_else(String::new, |flair| escape(flair))
        );
        let hidden = [
            ("r", &*community.name),
            ("name", self.reader),
            ("back", &self.back(community.id)),
        ];
        format!(
            "<hr><h3>User flair</h3><details class=\"mine\"><summary>{}{}{}</summary>{}</details>",
            self.face(self.reader),
            escape(self.reader),
            self.chip(&community.name, self.reader),
            sheet("selectflair", &hidden, &field, "Apply")
        )
    }

    /// The largest communities, beside the posts of all.
    pub(super) fn popular(&self) -> String {
        let largest = self
            .site
            .largest(self.reader)
            .into_iter()
            .take(5)
            .map(|community| {
                let name = &community.name;
                format!(
                    "<li><a href=\"/r/{name}/\">{}<span>r/{name}<small>{}</small></span></a></li>",
                    self.badge(name),
                    members(community)
                )
            });
        format!(
            "<section class=\"card\"><h3>Popular Communities</h3><ul class=\"popular\">{}</ul>\
             <a class=\"see\" href=\"/subreddits\">See more</a></section>",
            largest.collect::<String>()
        )
    }
}
