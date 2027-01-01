"""PRAW, the best known client of Reddit, against this site.

Build and install first. Run both ends with only loopback up.

    cargo build -p fictionet-web-app-reddit --example serve
    cd crates/web-apps/reddit/checks/python
    python -m venv venv && venv/bin/pip install -r requirements.txt
    unshare -Urn sh -ec 'ip link set lo up; venv/bin/python -m unittest'
"""

import unittest
import urllib.parse

import praw
import prawcore
import requests
import served
from praw.exceptions import RedditAPIException
from prawcore.exceptions import Forbidden, NotFound, Redirect

setUpModule = served.start
tearDownModule = served.stop


def names(things):
    return [thing.name for thing in things]


def ids(things):
    return [thing.id for thing in things]


class Check(unittest.TestCase):
    """ann, who has a community, and bob."""

    def client(self, **settings):
        # The suite makes more clients than there are simultaneous slots.
        # Release their keep-alive sockets at the end of each test.
        session = requests.Session()
        session.trust_env = False
        self.addCleanup(session.close)
        return praw.Reddit(requestor_kwargs={"session": session}, **settings)

    def setUp(self):
        self.browsers = [served.Browser(served.fresh(name)) for name in ("ann", "bob")]
        self.ann, self.bob = (self.client(**browser.script()) for browser in self.browsers)
        self.place = served.fresh("kites")
        self.ann.subreddit.create(
            self.place, title="Kites", link_type="any", subreddit_type="public", wikimode="modonly"
        )
        self.hers = self.ann.subreddit(self.place)
        self.his = self.bob.subreddit(self.place)

    def refused(self, code):
        """That what is done inside is refused with `code`."""
        check = self

        class Refused:
            def __enter__(self):
                self.context = check.assertRaises(RedditAPIException)
                self.raised = self.context.__enter__()

            def __exit__(self, *error):
                handled = self.context.__exit__(*error)
                check.assertEqual(self.raised.exception.items[0].error_type, code)
                return handled

        return Refused()


class Posts(Check):
    def test_a_post_comes_back_as_it_was_written(self):
        made = self.his.submit("Hello & <hi>", selftext="**body** & <b>", nsfw=True)
        post = self.ann.submission(made.id)
        self.assertEqual((post.title, post.selftext), ("Hello & <hi>", "**body** & <b>"))
        self.assertTrue(post.over_18 and post.is_self)
        self.assertEqual(post.author, self.browsers[1].name)
        self.assertIn("<strong>body</strong>", post.selftext_html)
        url = "https://example.com/a?b=1&c=2"
        link = self.his.submit("link", url=url)
        self.assertEqual(self.ann.submission(link.id).url, url)
        self.assertEqual(ids(self.ann.info(url=url)), [link.id])

    def test_a_thread_of_comments_is_whole(self):
        post = self.his.submit("deep", selftext="")
        first = self.ann.submission(post.id).reply("first")
        last = self.bob.comment(first.id).reply("second")
        self.assertEqual(last.parent().body, "first")
        for number in range(14):
            last = last.reply(f"below {number}")
        for number in range(30):
            self.ann.submission(post.id).reply(f"beside {number}")
        post = self.ann.submission(post.id)
        post.comment_limit = 5
        post.comments.replace_more(limit=None)
        self.assertEqual(len(post.comments.list()), 46)
        self.assertEqual(post.num_comments, 46)

    def test_what_is_written_can_be_changed(self):
        post = self.his.submit("a title", selftext="old")
        comment = self.ann.submission(post.id).reply("old")
        self.assertEqual(comment.edit("new").body, "new")
        self.assertEqual(self.bob.comment(comment.id).body, "new")
        with self.assertRaises(RedditAPIException):
            self.bob.comment(comment.id).edit("mine")
        comment.delete()
        gone = self.ann.comment(comment.id)
        gone.refresh()
        self.assertEqual((gone.body, gone.author), ("[deleted]", None))

    def test_votes_count(self):
        comment = self.his.submit("a title", selftext="").reply("words")
        seen = lambda: self.ann.comment(comment.id).score
        hers = self.ann.comment(comment.id)
        for vote, score in ((hers.upvote, 2), (hers.downvote, 0), (hers.clear_vote, 1)):
            vote()
            self.assertEqual(seen(), score)

    def test_every_list_has_the_posts(self):
        posts = [self.his.submit(title, selftext="") for title in ("one", "two")]
        found = {post.id for post in posts}
        for order in ("hot", "new", "top", "rising", "controversial"):
            with self.subTest(order):
                self.assertEqual(set(ids(getattr(self.hers, order)())), found)
        self.assertEqual(ids(self.hers.new()), [posts[1].id, posts[0].id])
        self.assertEqual(ids(self.hers.search("two")), [posts[1].id])
        # More than a page has.
        everything = ids(self.ann.subreddit("all").new(limit=None))
        self.assertGreater(len(everything), 100)
        self.assertEqual(len(set(everything)), len(everything))
        both = self.ann.subreddit(f"{self.place}+BreadFails").new(limit=5)
        self.assertEqual(ids(both)[:2], [posts[1].id, posts[0].id])

    def test_what_a_user_keeps(self):
        post = self.his.submit("a title", selftext="")
        me = self.bob.user.me()
        post.save()
        self.assertEqual(ids(me.saved()), [post.id])
        post.unsave()
        self.assertEqual(ids(me.saved()), [])
        post.hide()
        self.assertEqual(ids(me.hidden()), [post.id])
        self.assertEqual(ids(me.upvoted()), [post.id])

    def test_a_stream_has_what_is_there(self):
        for number in range(3):
            self.his.submit(f"number {number}", selftext="")
        seen = []
        for post in self.hers.stream.submissions(pause_after=0):
            if post is None:
                break
            seen.append(post.title)
        self.assertEqual(seen, ["number 0", "number 1", "number 2"])


class Users(Check):
    def test_an_account(self):
        name = self.browsers[1].name
        self.assertEqual(self.bob.user.me().name, name)
        self.his.submit("a title", selftext="").reply("words")
        bob = self.ann.redditor(name)
        self.assertEqual(len(list(bob.submissions.new())), 1)
        self.assertEqual(len(list(bob.comments.new())), 1)
        self.assertFalse(self.ann.username_available(name))
        self.assertTrue(self.ann.username_available(served.fresh("free")))
        with self.assertRaises(NotFound):
            self.ann.redditor("gone_x").id

    def test_communities(self):
        self.his.subscribe()
        self.assertEqual([s.display_name for s in self.bob.user.subreddits()], [self.place])
        self.his.unsubscribe()
        self.assertEqual(list(self.bob.user.subreddits()), [])
        found = self.bob.subreddits.search_by_name(self.place)
        self.assertEqual([s.display_name for s in found], [self.place])
        with self.assertRaises(Redirect):
            list(self.ann.subreddit("nowhere_x").new())

    def test_messages(self):
        ann, bob = (browser.name for browser in self.browsers)
        self.ann.redditor(bob).message(subject="hey", message="there")
        [message] = self.bob.inbox.unread()
        self.assertEqual((message.subject, message.body, message.author), ("hey", "there", ann))
        message.mark_read()
        self.assertEqual(list(self.bob.inbox.unread()), [])
        message.reply("back")
        [answer] = self.ann.inbox.messages()
        self.assertEqual((answer.body, answer.parent_id), ("back", message.fullname))
        [first] = self.ann.inbox.sent()
        self.assertEqual(first.body, "there")

    def test_replies_and_mentions(self):
        post = self.his.submit("a title", selftext="")
        comment = self.ann.submission(post.id).reply("answer")
        [reply] = self.bob.inbox.submission_replies()
        self.assertEqual((reply.id, reply.subject), (comment.id, "post reply"))
        other = self.client(**served.Browser(served.fresh("cy")).script())
        named = other.submission(post.id).reply(f"ask u/{self.browsers[0].name}")
        [mention] = self.ann.inbox.mentions()
        self.assertEqual((mention.id, mention.subject), (named.id, "username mention"))
        self.bob.inbox.mark_all_read()
        self.assertEqual(list(self.bob.inbox.unread()), [])


class Moderators(Check):
    def test_posts(self):
        his = self.his.submit("a title", selftext="")
        post = self.ann.submission(his.id)
        seen = lambda: self.bob.submission(his.id)
        post.mod.lock()
        with self.refused("THREAD_LOCKED"):
            seen().reply("words")
        post.mod.unlock()
        post.mod.sticky()
        self.assertEqual(self.his.sticky(number=1), his)
        post.mod.flair(text="Built")
        self.assertEqual(seen().link_flair_text, "Built")
        post.mod.spoiler()
        self.assertTrue(seen().spoiler)
        comment = post.reply("words")
        comment.mod.distinguish()
        self.assertEqual(self.bob.comment(comment.id).distinguished, "moderator")

        seen().report("Spam")
        [reported] = self.hers.mod.reports()
        self.assertEqual(reported.user_reports[0][:2], ["Spam", 1])
        post.mod.remove()
        self.assertEqual(ids(self.hers.mod.spam()), [his.id])
        self.assertEqual(ids(self.his.new()), [])
        post.mod.approve()
        self.assertEqual(ids(self.his.new()), [his.id])

    def test_who_can_write(self):
        name = self.browsers[1].name
        self.hers.banned.add(name, ban_reason="spam")
        self.assertEqual(names(self.hers.banned()), [name])
        with self.refused("SUBREDDIT_NOTALLOWED"):
            self.his.submit("a title", selftext="")
        self.hers.banned.remove(name)
        self.hers.mod.update(subreddit_type="restricted")
        with self.refused("SUBREDDIT_NOTALLOWED"):
            self.his.submit("a title", selftext="")
        self.hers.contributor.add(name)
        self.assertEqual(names(self.hers.contributor()), [name])
        self.his.submit("a title", selftext="")

    def test_a_private_community(self):
        self.hers.mod.update(subreddit_type="private", title="Closed")
        self.assertEqual(self.hers.mod.settings()["title"], "Closed")
        with self.assertRaises(Forbidden):
            list(self.his.new())
        self.hers.contributor.add(self.browsers[1].name)
        self.assertEqual(list(self.his.new()), [])
        self.his.contributor.leave()
        with self.assertRaises(Forbidden):
            list(self.his.new())

    def test_permissions(self):
        ann, bob = (browser.name for browser in self.browsers)
        self.hers.moderator.invite(bob, permissions=["posts", "wiki"])
        self.assertEqual(names(self.hers.moderator.invited()), [bob])
        self.his.mod.accept_invite()
        self.assertEqual(names(self.hers.moderator()), [ann, bob])
        [him] = self.hers.moderator(redditor=bob)
        self.assertEqual(sorted(him.mod_permissions), ["posts", "wiki"])
        with self.assertRaises(Forbidden):
            self.his.banned.add(ann)
        self.hers.moderator.update(bob, permissions=["access"])
        [him] = self.hers.moderator(redditor=bob)
        self.assertEqual(him.mod_permissions, ["access"])
        self.his.moderator.leave()
        self.assertEqual(names(self.hers.moderator()), [ann])
        with self.refused("NO_INVITE_FOUND"):
            self.his.mod.accept_invite()

    def test_user_flair(self):
        bob = self.browsers[1].name
        self.hers.flair.set(bob, text="Pilot")
        [flair] = self.hers.flair(redditor=bob)
        self.assertEqual((flair["user"].name, flair["flair_text"]), (bob, "Pilot"))
        post = self.his.submit("a title", selftext="")
        self.assertEqual(self.ann.submission(post.id).author_flair_text, "Pilot")
        [done] = self.hers.flair.update([{"user": bob, "flair_text": "Builder"}])
        self.assertTrue(done["ok"])
        self.hers.flair.delete(bob)
        self.assertEqual(list(self.hers.flair()), [])

    def test_the_wiki(self):
        bob = self.browsers[1].name
        page = self.hers.wiki.create(name="index", content="# Knots", reason="start")
        self.assertIn("<h1", self.his.wiki["index"].content_html)
        first = page.revision_id
        page.edit(content="# Lines", reason="better")
        self.assertEqual(self.his.wiki["index"].content_md, "# Lines")
        revisions = list(self.his.wiki["index"].revisions())
        self.assertEqual([its["reason"] for its in revisions], ["better", "start"])
        self.assertEqual(page.revision(first).content_md, "# Knots")
        with self.assertRaises(prawcore.exceptions.Conflict):
            page.edit(content="late", previous=first)

        with self.assertRaises(Forbidden):
            self.his.wiki["index"].edit(content="mine")
        page.mod.update(listed=True, permlevel=1)
        page.mod.add(bob)
        [editor] = page.mod.settings()["editors"]
        self.assertEqual(editor["data"]["name"], bob)
        self.his.wiki["index"].edit(content="his")
        self.assertEqual(self.hers.wiki["index"].revision_by, bob)
        self.assertEqual(names(self.hers.wiki), ["index"])
        with self.assertRaises(NotFound):
            self.his.wiki["nothing"].content_md


class ModMail(Check):
    def setUp(self):
        super().setUp()
        self.his.message(subject="My post", message="Why is it *gone*?")
        [self.conversation] = self.hers.modmail.conversations()

    def fetched(self):
        return self.hers.modmail(self.conversation.id)

    def test_a_conversation(self):
        ann, bob = (browser.name for browser in self.browsers)
        self.assertEqual(self.conversation.subject, "My post")
        self.assertEqual(self.conversation.participant, bob)
        self.assertEqual(self.conversation.owner, self.place)
        said = self.conversation.reply(body="It was a repost.", author_hidden=True)
        self.assertEqual((said.author, said.is_internal), (ann, False))
        self.conversation.reply(body="be kind", internal=True)
        self.assertEqual(
            [(its.body_markdown, its.is_internal) for its in self.fetched().messages],
            [("Why is it *gone*?", False), ("It was a repost.", False), ("be kind", True)],
        )
        [got] = self.bob.inbox.messages()
        self.assertEqual((got.body, got.author), ("It was a repost.", None))
        self.assertEqual(got.subreddit, self.place)
        got.reply("Oh.")
        self.assertEqual(self.fetched().messages[-1].body_markdown, "Oh.")

    def test_its_state(self):
        self.conversation.highlight()
        self.assertTrue(self.fetched().is_highlighted)
        self.assertEqual(ids(self.hers.modmail.conversations(state="highlighted")), [self.conversation.id])
        self.conversation.unhighlight()
        self.conversation.archive()
        self.assertEqual(ids(self.hers.modmail.conversations()), [])
        self.conversation.unarchive()
        actions = [action.action_type_id for action in self.fetched().mod_actions]
        self.assertEqual(actions, [0, 1, 2, 3])

    def test_what_is_new(self):
        count = lambda: self.hers.modmail.unread_count()["new"]
        self.assertEqual(count(), 1)
        self.hers.modmail(self.conversation.id, mark_read=True).subject
        self.assertEqual(count(), 0)
        self.conversation.unread()
        self.assertEqual(count(), 1)
        self.assertEqual(ids(self.hers.modmail.bulk_read(state="new")), [self.conversation.id])
        self.assertEqual(count(), 0)
        self.conversation.unread()
        self.conversation.read()
        self.assertEqual(count(), 0)

    def test_a_muted_user(self):
        self.conversation.mute(num_days=7)
        self.assertTrue(self.fetched().user.mute_status["isMuted"])
        self.assertEqual(names(self.hers.muted()), [self.browsers[1].name])
        with self.refused("USER_MUTED"):
            self.his.message(subject="Hey", message="Hello?")
        self.conversation.unmute()
        self.his.message(subject="Hey", message="Hello?")
        self.assertEqual(len(list(self.hers.modmail.conversations())), 2)

    def test_one_that_a_moderator_begins(self):
        bob = self.browsers[1].name
        made = self.hers.modmail.create(
            subject="Welcome", body="Hi", recipient=bob, author_hidden=True
        )
        self.assertEqual((made.subject, made.participant), ("Welcome", bob))
        self.ann.redditor(bob).message(
            subject="Rules", message="Read them", from_subreddit=self.place
        )
        self.assertEqual(
            [(its.subject, its.author) for its in self.bob.inbox.messages()],
            [("Rules", None), ("Welcome", None)],
        )
        self.assertEqual([its.display_name for its in self.hers.modmail.subreddits()], [self.place])


class Apps(Check):
    def test_a_wrong_password(self):
        script = self.browsers[0].script()
        for wrong, error in (
            ({"password": "no"}, prawcore.exceptions.OAuthException),
            ({"client_secret": "no"}, prawcore.exceptions.ResponseException),
        ):
            with self.subTest(wrong), self.assertRaises(error):
                self.client(**{**script, **wrong}).user.me()

    def test_an_app_without_a_user_reads(self):
        reddit = self.client(**self.browsers[0].app("script"))
        self.assertTrue(reddit.read_only)
        post = self.his.submit("a title", selftext="")
        self.assertEqual(ids(reddit.subreddit(self.place).new()), [post.id])

    def test_a_user_allows_an_app_something(self):
        app = self.browsers[0].app("web")
        reddit = self.client(**app, redirect_uri=served.CALLBACK)
        url = reddit.auth.url(scopes=["identity", "read"], state="xyz", duration="permanent")
        back = urllib.parse.urlparse(self.browsers[1].allow(url))
        answer = urllib.parse.parse_qs(back.query)
        self.assertEqual(answer["state"], ["xyz"])
        refresh = reddit.auth.authorize(answer["code"][0])
        self.assertEqual(reddit.user.me(), self.browsers[1].name)
        self.assertEqual(reddit.auth.scopes(), {"identity", "read"})
        later = self.client(**app, refresh_token=refresh)
        self.assertEqual(later.user.me(), self.browsers[1].name)
        with self.assertRaises(prawcore.exceptions.InsufficientScope):
            later.subreddit(self.place).submit("a title", selftext="")

    def test_an_installed_app_gets_a_token_at_once(self):
        app = self.browsers[0].app("installed")
        reddit = self.client(**app, redirect_uri=served.CALLBACK)
        url = reddit.auth.url(scopes=["identity"], state="xyz", implicit=True)
        back = urllib.parse.urlparse(self.browsers[1].allow(url))
        answer = dict(urllib.parse.parse_qsl(back.fragment))
        self.assertEqual(answer["state"], "xyz")
        reddit.auth.implicit(
            access_token=answer["access_token"],
            expires_in=int(answer["expires_in"]),
            scope=answer["scope"],
        )
        self.assertEqual(reddit.user.me(), self.browsers[1].name)

    def test_requests_are_counted(self):
        reddit = self.client(**self.browsers[0].script())
        for used in (1, 2):
            reddit.user.me(use_cache=False)
            limits = reddit.auth.limits
            self.assertEqual((limits["used"], limits["remaining"]), (used, served.REQUESTS - used))
