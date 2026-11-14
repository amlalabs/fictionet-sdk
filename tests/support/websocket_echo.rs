//! The echo loops shared by transport tests and exhaustive exploration.

use fictionet::stdlib::{
    codec::{Side, Stream, Wire},
    network::{Connection, ConnectionExt},
    protocols::websocket::{Message, Messages},
};

/// The two echo services exercised by the transport tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Style {
    /// Echoes text with the service prefix and declines binary messages.
    Prefixed,
    /// Echoes either data message unchanged.
    Plain,
}

/// Handles messages serially and returns after writing the close reply.
pub async fn echo(
    cx: &fictionet::Cx,
    mut conn: Box<dyn Connection>,
    style: Style,
) -> fictionet::Result {
    let mut stream = Stream::new(Messages::for_receiver(Side::Server));
    let mut buf = [0; 4096];
    loop {
        while let Some(message) = stream.next() {
            let reply = match message.map_err(|e| fictionet::Error::msg(e.to_string()))? {
                Message::Text(text) if style == Style::Prefixed => {
                    Message::Text(format!("echo: {text}"))
                }
                Message::Binary(_) if style == Style::Prefixed => return Ok(()),
                Message::Ping(payload) => Message::Pong(payload),
                Message::Pong(_) => continue,
                other => other,
            };
            let closing = matches!(reply, Message::Close(_));
            cx.until_cancelled(conn.write_all(&reply.to_frame(None)?.to_bytes()?))
                .await?;
            if closing {
                return Ok(());
            }
        }
        let n = cx.until_cancelled(conn.read(&mut buf)).await?;
        if n == 0 {
            return Ok(());
        }
        assert_eq!(stream.push(&buf[..n]), n);
    }
}
