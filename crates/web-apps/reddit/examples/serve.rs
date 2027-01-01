//! Serves a simulated Reddit with sample communities, posts and photos on
//! Fictionet's TCP/IP stack, to look at it in a browser and to take part.
//!
//! Its network card is a TUN device of Linux: what the computer sends there, the
//! stack receives. Make one, once until the next restart, and name the site:
//!
//! ```sh
//! sudo ip tuntap add dev reddit0 mode tun user $USER
//! sudo ip addr add 10.7.0.1/24 dev reddit0
//! sudo ip link set reddit0 up
//! echo '10.7.0.2 reddit.test api.reddit.test ann.reddit.test bob.reddit.test ann.api.reddit.test bob.api.reddit.test' | sudo tee -a /etc/hosts
//! ```
//!
//! Then serve it, as yourself. `sudo ip link del reddit0` takes the device away.
//!
//! ```sh
//! cargo run -p fictionet-web-app-reddit --example serve
//! ```
//!
//! At <http://reddit.test/> you sign up and log in as on Reddit, and at
//! <http://ann.reddit.test/> you are `ann` without. The site for programs is at
//! <http://api.reddit.test/>, for an app that you make at
//! <http://reddit.test/prefs/apps>, or as `ann` at `ann.api.reddit.test`. PRAW
//! works with it. Keep the demo local. Its HTTP listener sends cookies over
//! plain HTTP and the aliases for ann and bob grant access without passwords.
//!
//! ```python
//! praw.Reddit(
//!     client_id=..., client_secret=..., username=..., password=..., user_agent="me",
//!     reddit_url="http://reddit.test", oauth_url="http://api.reddit.test",
//! )
//! ```
//!
//! The sample is in `examples/sample`, and `pictures.tsv` there says where each
//! photo is from. To serve another site, give a directory with the file
//! `start.json` and, if it has pictures, the directory `pictures`, and then a
//! port. Without a port the directory is only checked.
//!
//! The client checks pass `--loopback` after the port in a private network
//! with only loopback. A local byte relay joins each program to a Fictionet
//! TCP stream in that network. In this mode only, a single label before
//! `reddit.test` names a test user. See the commands in `checks/`.

#[cfg(target_os = "linux")]
#[path = "serve/linux.rs"]
mod linux;

#[cfg(target_os = "linux")]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    linux::main()
}

#[cfg(not(target_os = "linux"))]
fn main() {
    eprintln!("this example needs a TUN device of Linux");
}
