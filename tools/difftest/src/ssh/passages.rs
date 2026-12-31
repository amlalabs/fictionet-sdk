//! The passages that the judge holds a server to, word for word.

use std::fmt;

/// A place in an RFC or a draft, and what it says there.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Passage {
    /// The name of the text, as `rfc/texts` has it.
    pub text: &'static str,
    pub section: &'static str,
    pub words: &'static str,
}

impl fmt::Display for Passage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            text,
            section,
            words,
        } = self;
        write!(f, "{text} section {section}: \"{words}\"")
    }
}

macro_rules! passages {
    ($($name:ident = $text:literal, $section:literal, $words:literal;)*) => {
        $(pub const $name: &Passage = &Passage {
            text: $text,
            section: $section,
            words: $words,
        };)*

        #[cfg(test)]
        const ALL: &[&Passage] = &[$($name),*];
    };
}

passages! {
    IDENTIFICATION = "rfc4253", "4.2",
        "This identification string MUST be SSH-protoversion-softwareversion SP comments CR LF";
    NO_ALGORITHM = "rfc4253", "7.1",
        "If there is no such algorithm, both sides MUST disconnect.";
    WRONG_GUESS = "rfc4253", "7.1",
        "If the other party's guess was wrong, and this field was TRUE, the next packet MUST be silently ignored";
    GUESS_FOLLOWS = "rfc4253", "7.1",
        "If a guessed packet will be sent, this MUST be TRUE.";
    BOTH_KEXINIT = "rfc4253", "7.1",
        "Key exchange begins by each side sending the following packet:";
    EXCHANGE_AGAIN = "rfc4253", "9",
        "When this message is received, a party MUST respond with its own SSH_MSG_KEXINIT message, except when the received SSH_MSG_KEXINIT already was a reply.";
    IN_EXCHANGE = "rfc4253", "7.1",
        "until it has sent a SSH_MSG_NEWKEYS message (Section 7.3), it MUST NOT send any messages other than:";
    STRAY = "rfc4253", "7.1",
        "After the SSH_MSG_KEXINIT message exchange, the key exchange algorithm is run.";
    NEW_KEYS = "rfc4253", "7.3",
        "Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.";
    SHARE_REPLY = "rfc4253", "8",
        "S sends (K_S || f || s) to C.";
    SHARE_RANGE = "rfc8268", "4",
        "DH Public Key values MUST be checked and both conditions: 1 < e < p-1 1 < f < p-1 MUST be true.";
    SERVICE = "rfc4253", "10",
        "If the server supports the service (and permits the client to use it), it MUST respond with the following:";
    SERVICE_REJECTED = "rfc4253", "10",
        "If the server rejects the service request, it SHOULD send an appropriate SSH_MSG_DISCONNECT message and MUST disconnect.";
    SERVICE_ONCE = "rfc4253", "10",
        "After the key exchange, the client requests a service.";
    DISCONNECT = "rfc4253", "11.1",
        "This message causes immediate termination of the connection.";
    IGNORE = "rfc4253", "11.2",
        "All implementations MUST understand (and ignore) this message at any time (after receiving the identification string).";
    DEBUG = "rfc4253", "11.3",
        "All implementations MUST understand this message, but they are allowed to ignore it.";
    UNIMPLEMENTED = "rfc4253", "11.4",
        "An implementation MUST respond to all unrecognized messages with an SSH_MSG_UNIMPLEMENTED message in the order in which the messages were received.";
    PACKET = "rfc4253", "6",
        "byte[n1] payload; n1 = packet_length - padding_length - 1";
    AUTH_SERVICE = "rfc4252", "5",
        "In any case, if the service does not exist, authentication MUST NOT be accepted.";
    AUTH_USER = "rfc4252", "5",
        "In any case, if the 'user name' does not exist, the authentication request MUST NOT be accepted.";
    AUTH_CHANGE = "rfc4252", "5",
        "If it is unable to flush an authentication state, it MUST disconnect if the 'user name' or 'service name' changes.";
    AUTH_UNKNOWN = "rfc4252", "5",
        "the server SHOULD simply reject requests that it does not recognize.";
    AUTH_NONE = "rfc4252", "5.2",
        "Otherwise, the server MUST return SSH_MSG_USERAUTH_FAILURE";
    AUTH_NONE_LISTED = "rfc4252", "5.2",
        "This 'method name' MUST NOT be listed as supported by the server.";
    AUTH_LATE = "rfc4252", "5.3",
        "All authentication related messages received after sending this message SHOULD be silently ignored.";
    AUTH_FIRST = "rfc4252", "6",
        "receiving one of them before authentication is complete is an error, to which the server MUST respond by disconnecting";
    AUTH_SERVER_ONLY = "rfc4252", "6",
        "These messages are only sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST messages).";
    AUTH_KEY = "rfc4252", "7",
        "If both hold, the authentication request MUST be accepted; otherwise, it MUST be rejected.";
    AUTH_QUERY = "rfc4252", "7",
        "The server MUST respond to this message with either SSH_MSG_USERAUTH_FAILURE or with the following:";
    AUTH_PASSWORD = "rfc4252", "8",
        "Normally, the server responds to this message with success or failure.";
    GLOBAL = "rfc4254", "4",
        "The recipient will respond to this message with SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is TRUE.";
    GLOBAL_UNKNOWN = "rfc4254", "4",
        "If the recipient does not recognize or support the request, it simply responds with SSH_MSG_REQUEST_FAILURE.";
    CHANNEL_NUMBER = "rfc4254", "5",
        "Channels are identified by numbers at each end.";
    OPEN = "rfc4254", "5.1",
        "The remote side then decides whether it can open the channel, and responds with either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or SSH_MSG_CHANNEL_OPEN_FAILURE.";
    OPEN_UNKNOWN = "rfc4254", "5.1",
        "then the 'reason code' MUST be 0x00000003, as described above, if the 'reason code' is sent.";
    WINDOW = "rfc4254", "5.2",
        "The window size is decremented by the amount of data sent. Both parties MAY ignore all extra data sent after the allowed window is empty.";
    WINDOW_LIMIT = "rfc4254", "5.2",
        "The window MUST NOT be increased above 2^32 - 1 bytes.";
    MOST_DATA = "rfc4254", "5.2",
        "The maximum amount of data allowed is determined by the maximum packet size for the channel, and the current window size, whichever is smaller.";
    DATA_TYPES = "rfc4254", "5.2",
        "The available types and their interpretation depend on the type of channel.";
    EOF = "rfc4254", "5.3",
        "When a party will no longer send more data to a channel, it SHOULD send SSH_MSG_CHANNEL_EOF.";
    CLOSE = "rfc4254", "5.3",
        "Upon receiving this message, a party MUST send back an SSH_MSG_CHANNEL_CLOSE unless it has already sent this message for the channel.";
    CLOSED = "rfc4254", "5.3",
        "The channel is considered closed for a party when it has both sent and received SSH_MSG_CHANNEL_CLOSE";
    REQUEST = "rfc4254", "5.4",
        "If 'want reply' is FALSE, no response will be sent to the request. Otherwise, the recipient responds with either SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific continuation messages.";
    REQUEST_UNKNOWN = "rfc4254", "5.4",
        "If the request is not recognized or is not supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.";
    ONE_PROGRAM = "rfc4254", "6.5",
        "Only one of these requests can succeed per channel.";
    PROGRAM_STREAMS = "rfc4254", "6.5",
        "All input and output from these SHOULD be redirected to the channel or to the encrypted tunnel.";
    WINDOW_CHANGE = "rfc4254", "6.7",
        "A response SHOULD NOT be sent to this message.";
    AUTH_ATTEMPTS = "rfc4252", "4",
        "the implementation SHOULD limit the number of failed authentication attempts a client may perform in a single session (the RECOMMENDED limit is 20 attempts). If the threshold is exceeded, the server SHOULD disconnect.";
    FORWARD = "rfc4254", "7.1",
        "if it wishes that connections to a port on the other side be forwarded to the local side, it must explicitly request this.";
    FORWARD_LOW = "rfc4254", "7.1",
        "Implementations should only allow forwarding privileged ports if the user has been authenticated as a privileged user.";
    FORWARD_PICKED = "rfc4254", "7.1",
        "the server allocates the next available unprivileged port number and replies with the following message; otherwise, there is no response-specific data.";
    FORWARD_CANCEL = "rfc4254", "7.1",
        "A port forwarding can be canceled with the following message.";
    FORWARDED = "rfc4254", "7.2",
        "When a connection comes to a port for which remote forwarding has been requested, a channel is opened to forward the port to the other side.";
    DIRECT = "rfc4254", "7.2",
        "The 'host to connect' and 'port to connect' specify the TCP/IP host and port where the recipient should connect the channel.";
    STRICT = "draft-miller-sshm-strict-kex-01", "3.2",
        "When strict KEX is enabled, implementations MUST terminate the connection if they receive a non-KEX message during the initial key exchange.";
    STRICT_FIRST = "draft-miller-sshm-strict-kex-01", "3.2",
        "implementations MUST verify that the SSH_MSG_KEXINIT was the first message received from the peer.";
    STRICT_ONCE = "draft-miller-sshm-strict-kex-01", "3.2",
        "implementations MUST additionally ensure that any message permitted during KEX only be accepted the expected number of times.";
}

#[cfg(test)]
mod tests {
    use super::ALL;

    /// `text` on one line, without the page breaks.
    fn line(text: &str) -> String {
        let page = |line: &&str| !line.contains("[Page ") && !line.starts_with("RFC ");
        let lines: Vec<&str> = text.lines().filter(page).collect();
        let words = lines.join(" ").replace('\u{c}', " ");
        words.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn every_passage_is_in_its_text() {
        for passage in ALL {
            let path = format!(
                "{}/../../rfc/texts/{}.txt",
                env!("CARGO_MANIFEST_DIR"),
                passage.text
            );
            let text = line(&std::fs::read_to_string(path).expect("the text is there"));
            let heading = format!(" {}. ", passage.section);
            assert!(text.contains(&heading), "{passage:?}");
            assert!(text.contains(passage.words), "{passage:?}");
        }
    }
}
