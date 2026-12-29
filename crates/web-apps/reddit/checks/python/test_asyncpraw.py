"""Async PRAW against this site. `test_praw.py` says how to run it."""

import unittest

import asyncpraw
import served

setUpModule = served.start
tearDownModule = served.stop


class Check(unittest.IsolatedAsyncioTestCase):
    async def test_a_user_takes_part(self):
        browser = served.Browser(served.fresh("ann"))
        async with asyncpraw.Reddit(**browser.script()) as reddit:
            self.assertEqual((await reddit.user.me()).name, browser.name)
            community = await reddit.subreddit("BreadFails")
            made = await community.submit("Flat again", selftext="words")
            comment = await made.reply("one")
            await comment.edit("two")
            post = await reddit.submission(made.id)
            await post.comments.replace_more(limit=None)
            self.assertEqual([its.body for its in post.comments.list()], ["two"])
            self.assertEqual(post.title, "Flat again")
            new = [its.id async for its in community.new(limit=1)]
            self.assertEqual(new, [made.id])
            await made.delete()
            new = [its.id async for its in community.new(limit=1)]
            self.assertNotEqual(new, [made.id])
