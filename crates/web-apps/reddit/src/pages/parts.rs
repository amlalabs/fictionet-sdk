//! Small parts that many pages have.

use super::words::counted;
use crate::{Community, HOST, Label, Post};
use alloc::format;
use alloc::string::String;
use fictionet_web_app_common::{encode, escape};

/// The path of the picture `name`.
pub(super) fn media(name: &str) -> String {
    format!("/media/{}", encode(name))
}

/// The picture `name` in a post with the title `title`, on a blurred copy of
/// itself.
pub(super) fn picture(name: &str, title: &str) -> String {
    let path = media(name);
    format!(
        "<div class=\"photo\"><img class=\"behind\" src=\"{path}\" alt=\"\">\
         <img src=\"{path}\" alt=\"{}\"></div>",
        escape(title)
    )
}

/// What `post` is marked as, and its label.
pub(super) fn flair(post: &Post) -> String {
    let marks = [
        (Label::Nsfw, "nsfw", "NSFW"),
        (Label::Spoiler, "spoiler", "Spoiler"),
    ];
    let marks = marks.into_iter();
    let marks = marks.filter(|(label, ..)| post.changes.labels.contains(label));
    let marks = marks.map(|(_, class, name)| format!("<span class=\"{class}\">{name}</span>"));
    let flair = post.flair.as_deref().map(escape);
    let flair = flair.map(|flair| format!("<span>{flair}</span>"));
    let all: String = marks.chain(flair).collect();
    if all.is_empty() {
        all
    } else {
        format!("<p class=\"flair\">{all}</p>")
    }
}

/// The button that shows the address of `path`, to copy. `class` says how.
pub(super) fn share(path: &str, class: &str) -> String {
    format!(
        "<details class=\"share\" name=\"share\"><summary class=\"pill{class}\" \
         aria-label=\"Share\">{}<span>Share</span></summary><label>Link\
         <input value=\"https://{HOST}{path}\" readonly></label></details>",
        icon("share")
    )
}

/// The drawing `name` of [`DRAWINGS`].
pub(super) fn icon(name: &str) -> String {
    format!("<svg class=\"icon\" aria-hidden=\"true\"><use href=\"#icon-{name}\"/></svg>")
}

pub(super) fn user_path(name: &str) -> String {
    format!("/user/{}", encode(name))
}

pub(super) fn members(community: &Community) -> String {
    counted(community.subscribers() as i64, "member")
}

/// A menu of links, each with its name, its path and whether it is chosen.
pub(super) fn menu(label: &str, links: &[(&str, String, bool)]) -> String {
    let chosen = links.iter().find(|(_, _, chosen)| *chosen);
    let chosen = chosen.map_or("", |(name, _, _)| *name);
    format!(
        "<details class=\"menu\"><summary aria-label=\"{label}: {chosen}\">{chosen}{}</summary>\
         <nav aria-label=\"{label}\"><span class=\"weak\">{label}</span>{}</nav></details>",
        icon("chevron"),
        choices(links)
    )
}

/// Links to choose from as a row of tabs.
pub(super) fn tabs(links: &[(&str, String, bool)]) -> String {
    format!("<nav class=\"tabs\">{}</nav>", choices(links))
}

pub(super) fn choices(links: &[(&str, String, bool)]) -> String {
    let links = links.iter().map(|(name, path, chosen)| {
        let here = if *chosen {
            " aria-current=\"page\""
        } else {
            ""
        };
        format!("<a href=\"{}\"{here}>{name}</a>", escape(path))
    });
    links.collect()
}

/// A form of the class `class` that is sent to `action`, with `hidden` fields
/// besides what `content` has.
pub(super) fn form(class: &str, action: &str, hidden: &[(&str, &str)], content: &str) -> String {
    let class = if class.is_empty() {
        String::new()
    } else {
        format!(" class=\"{class}\"")
    };
    format!(
        "<form{class} method=\"post\" action=\"/post/{action}\">{}{content}</form>",
        self::hidden(hidden)
    )
}

/// A form to fill in, with a button called `button` below its `fields`.
pub(super) fn sheet(action: &str, hidden: &[(&str, &str)], fields: &str, button: &str) -> String {
    let end = format!(
        "{fields}<div class=\"end\"><button class=\"button primary\">{button}</button></div>"
    );
    form("sheet", action, hidden, &end)
}

/// A form that is nothing but the button called `button`.
pub(super) fn button(action: &str, hidden: &[(&str, &str)], button: &str) -> String {
    let button = format!("<button class=\"button\">{button}</button>");
    form("", action, hidden, &button)
}

/// Fields of a form that are not shown.
pub(super) fn hidden(fields: &[(&str, &str)]) -> String {
    let fields = fields.iter().map(|(name, value)| {
        let (name, value) = (escape(name), escape(value));
        format!("<input type=\"hidden\" name=\"{name}\" value=\"{value}\">")
    });
    fields.collect()
}

/// One of the values that the field `name` can have. `words` are HTML.
pub(super) fn radio(name: &str, value: &str, chosen: bool, words: &str) -> String {
    let checked = if chosen { " checked" } else { "" };
    format!(
        "<label class=\"choice\"><input type=\"radio\" name=\"{name}\" value=\"{}\" \
         required{checked}><span>{words}</span></label>",
        escape(value)
    )
}

/// A box to tick for the field `name`. `words` are HTML.
pub(super) fn tick(name: &str, ticked: bool, words: &str) -> String {
    let checked = if ticked { " checked" } else { "" };
    format!(
        "<label class=\"choice\"><input type=\"checkbox\" name=\"{name}\"{checked}>\
         <span>{words}</span></label>"
    )
}

/// Several fields that belong together, under the name `legend`.
pub(super) fn group(legend: &str, fields: &str) -> String {
    format!("<fieldset><legend>{legend}</legend>{fields}</fieldset>")
}

/// What is said where there is nothing, and what can be done about it.
pub(super) fn empty(heading: &str, more: &str) -> String {
    format!("<div class=\"empty\"><h2>{heading}</h2>{more}</div>")
}
