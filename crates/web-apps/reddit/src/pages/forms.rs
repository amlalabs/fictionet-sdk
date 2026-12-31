//! Forms on a page of their own.

use super::Page;
use super::moderation::kinds;
use super::parts::{hidden, sheet, tabs};
use crate::{Community, CommunityKind};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use fictionet_web_app_common::escape;

impl Page<'_> {
    /// The form for a post in the community `sr`, if that is one: for a text,
    /// or for the link or the picture that the query has as its `kind`.
    pub(super) fn submit(&self, sr: &str) -> String {
        let chosen = self.site.community(sr).ok();
        let choice = |community: &Community| {
            let same = chosen.is_some_and(|chosen| chosen.id == community.id);
            let selected = if same { " selected" } else { "" };
            format!(
                "<option value=\"{0}\"{selected}>r/{0}</option>",
                community.name
            )
        };
        let (joined, others): (Vec<_>, Vec<_>) = self
            .site
            .largest(self.reader)
            .into_iter()
            .filter(|community| self.site.may_post(self.reader, &community.name).is_ok())
            .partition(|community| community.members.contains(self.reader));
        let group = |label: &str, communities: Vec<&Community>| {
            if communities.is_empty() {
                return String::new();
            }
            let choices: String = communities.into_iter().map(choice).collect();
            format!("<optgroup label=\"{label}\">{choices}</optgroup>")
        };
        let kind = match self.url.query.get("kind") {
            kind @ ("link" | "image") => kind,
            _ => "self",
        };
        let tabs = tabs(&[
            ("Text", self.here(&[("kind", "")]), kind == "self"),
            ("Images", self.here(&[("kind", "image")]), kind == "image"),
            ("Link", self.here(&[("kind", "link")]), kind == "link"),
        ]);
        let (encoding, content) = match kind {
            "link" => (
                "",
                "<label>Link URL<input type=\"url\" name=\"url\" maxlength=\"2000\" \
                 pattern=\"https?://.+\" placeholder=\"https://\" required></label>",
            ),
            "image" => (
                " enctype=\"multipart/form-data\"",
                "<label class=\"file\">Image<input type=\"file\" name=\"file\" \
                 accept=\"image/jpeg,image/png,image/gif\" required></label>",
            ),
            _ => (
                "",
                "<label>Body text (optional)<textarea name=\"text\" rows=\"9\" \
                 maxlength=\"40000\"></textarea></label>",
            ),
        };
        let main = format!(
            "<h1 class=\"plain\">Create post</h1>\
             <form class=\"sheet\" method=\"post\" action=\"/post/submit\"{encoding}>\
             {}\
             <label class=\"choose\"><span>Community</span><select name=\"sr\" required>\
             <option value=\"\">Select a community</option>{}{}</select></label>{tabs}\
             <label>Title<input name=\"title\" maxlength=\"300\" autocomplete=\"off\" required>\
             </label>{content}\
             <div class=\"end\"><button class=\"button primary\">Post</button></div></form>",
            hidden(&[("kind", kind)]),
            group("Your communities", joined),
            group("Other communities", others)
        );
        let aside = chosen.map_or_else(String::new, |community| self.community_card(community));
        self.whole("Submit to Reddit", &main, &aside)
    }

    pub(super) fn create(&self) -> String {
        let fields = format!(
            "<label>Community name<input name=\"name\" minlength=\"3\" maxlength=\"21\" \
             pattern=\"[A-Za-z0-9][A-Za-z0-9_]*\" autocomplete=\"off\" required>\
             <small>3 to 21 letters, digits or underscores. It cannot be changed later.</small>\
             </label>\
             <label>Title<input name=\"title\" maxlength=\"100\" autocomplete=\"off\" required>\
             </label>\
             <label>Description<textarea name=\"public_description\" rows=\"3\" \
             maxlength=\"500\"></textarea></label>\
             <label>About and rules<textarea name=\"description\" rows=\"7\" \
             maxlength=\"5120\"></textarea><small>Shown beside the posts. A line that starts \
             with a number, like “1. Be kind”, is a rule.</small></label>{}",
            kinds(CommunityKind::Public)
        );
        let main = format!(
            "<h1 class=\"plain\">Tell us about your community</h1>\
             <p class=\"weak\">A name and a description help people understand what your \
             community is all about.</p>{}",
            sheet("site_admin", &[], &fields, "Create Community")
        );
        self.whole("Create a community - Reddit", &main, "")
    }

    pub(super) fn compose(&self) -> String {
        let field = |name: &str| escape(self.url.query.get(name));
        let fields = format!(
            "<label>To<input name=\"to\" value=\"{}\" placeholder=\"Username or r/community\" \
             autocomplete=\"off\" required></label>\
             <label>Subject<input name=\"subject\" value=\"{}\" maxlength=\"100\" \
             autocomplete=\"off\" required></label>\
             <label>Message<textarea name=\"text\" rows=\"8\" maxlength=\"10000\" required>\
             </textarea></label>",
            field("to"),
            field("subject")
        );
        let form = sheet("compose", &[], &fields, "Send");
        let main = format!("<h1 class=\"plain\">New message</h1>{form}");
        self.whole("New message - Reddit", &main, "")
    }
}
