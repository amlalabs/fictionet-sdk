//! Real kernel clients. Called only on the private EC2 prober.
use honeypot_probe::{Fleet, Gates, Mptcp, PrivateHosts, Result, Ssh, Timing};
use serde_json::{Value, json};
use std::{
    fs,
    io::{self, Read, Write},
    net::{Ipv4Addr, SocketAddr, TcpStream, UdpSocket},
    os::fd::{AsRawFd, FromRawFd},
    path::PathBuf,
    process::{Command, Stdio},
    time::{Duration, Instant},
};
const SOL_MPTCP: libc::c_int = 284;
const SSH_COMMAND: &[u8] = b"whoami\n";
fn trap_json(response: &str) -> Result<Value> {
    let (_, body) = response.split_once("\r\n\r\n").ok_or("missing HTTP head")?;
    Ok(serde_json::from_str(body)?)
}

fn socket(protocol: libc::c_int) -> Result<TcpStream> {
    // SAFETY: socket takes scalar constants and returns a new owned descriptor.
    let fd = unsafe {
        libc::socket(
            libc::AF_INET,
            libc::SOCK_STREAM | libc::SOCK_CLOEXEC,
            protocol,
        )
    };
    if fd < 0 {
        return Err(io::Error::last_os_error().into());
    }
    // SAFETY: the successful socket call returned an exclusively owned stream descriptor.
    let stream = unsafe { TcpStream::from_raw_fd(fd) };
    stream.set_read_timeout(Some(Duration::from_secs(10)))?;
    stream.set_write_timeout(Some(Duration::from_secs(10)))?;
    Ok(stream)
}

fn connect_address(stream: &TcpStream, destination: Ipv4Addr, port: u16) -> io::Result<()> {
    let address = libc::sockaddr_in {
        sin_family: libc::AF_INET as libc::sa_family_t,
        sin_port: port.to_be(),
        sin_addr: libc::in_addr {
            s_addr: u32::from_ne_bytes(destination.octets()),
        },
        sin_zero: [0; 8],
    };
    // SAFETY: the live socket and complete sockaddr_in match the supplied address length.
    if unsafe {
        libc::connect(
            stream.as_raw_fd(),
            (&address as *const libc::sockaddr_in).cast(),
            std::mem::size_of_val(&address) as libc::socklen_t,
        )
    } != 0
    {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

pub struct Client {
    pub address: Ipv4Addr,
    pub directory: PathBuf,
}

impl Client {
    pub fn mptcp(&self) -> Result<Mptcp> {
        let mut stream = socket(libc::IPPROTO_MPTCP)?;
        connect_address(&stream, self.address, 80)?;
        let source = stream.local_addr()?;
        let request = format!(
            "GET / HTTP/1.1\r\nHost: {}\r\nConnection: close\r\n\r\n",
            self.address
        )
        .into_bytes();
        stream.write_all(&request)?;
        let mut response = Vec::new();
        loop {
            let mut bytes = [0; 4096];
            let count = stream.read(&mut bytes)?;
            if count == 0 {
                break;
            }
            response.extend_from_slice(&bytes[..count]);
            if response.len() > 1024 * 1024 {
                return Err("HTTP response exceeded bound".into());
            }
        }
        let mut headers = [httparse::EMPTY_HEADER; 64];
        let mut parsed = httparse::Response::new(&mut headers);
        let httparse::Status::Complete(head) = parsed.parse(&response)? else {
            return Err("incomplete HTTP response".into());
        };
        let length: usize = parsed
            .headers
            .iter()
            .find(|h| h.name.eq_ignore_ascii_case("content-length"))
            .ok_or("HTTP response has no length")?
            .value
            .iter()
            .map(|&b| char::from(b))
            .collect::<String>()
            .parse()?;
        if response.len() - head != length {
            return Err("incomplete HTTP body".into());
        }
        if !response.starts_with(b"HTTP/1.1 200")
            || !String::from_utf8_lossy(&response).contains("Caddy")
        {
            return Err("MPTCP did not receive the Caddy HTTP page".into());
        }
        // Linux MPTCP_INFO starts with eight byte fields, flags, then the local token.
        let mut info = [0u8; 256];
        let mut length = info.len() as libc::socklen_t;
        // SAFETY: the socket, output buffer and in/out length are live and large enough.
        if unsafe {
            libc::getsockopt(
                stream.as_raw_fd(),
                SOL_MPTCP,
                1,
                info.as_mut_ptr().cast(),
                &mut length,
            )
        } != 0
        {
            return Err(io::Error::last_os_error().into());
        }
        if length < 16 {
            return Err("truncated kernel MPTCP_INFO".into());
        }
        let flags = u32::from_ne_bytes(info[8..12].try_into()?);
        let token = u32::from_ne_bytes(info[12..16].try_into()?);
        if flags & 1 != 0 || flags & 2 == 0 {
            return Err("kernel MPTCP fell back or received no remote key".into());
        }
        Ok(Mptcp {
            source,
            destination: (self.address, 80).into(),
            flags,
            local_token: token,
            request,
            response,
        })
    }

    pub fn ssh(&self) -> Result<Ssh> {
        let key_path = self.directory.join("client-key");
        let key = Command::new("ssh-keygen")
            .args(["-q", "-t", "ed25519", "-N", "", "-f"])
            .arg(&key_path)
            .output()?;
        if !key.status.success() {
            return Err(format!("ssh-keygen: {}", String::from_utf8_lossy(&key.stderr)).into());
        }
        let log = fs::File::create(self.directory.join("ssh.log"))?;
        let mut child = Command::new("ssh")
            .args([
                "-v",
                "-T",
                "-F",
                "/dev/null",
                "-i",
                key_path.to_str().ok_or("key path is not UTF-8")?,
                "-o",
                "BatchMode=yes",
                "-o",
                "IdentitiesOnly=yes",
                "-o",
                "StrictHostKeyChecking=no",
                "-o",
                "UserKnownHostsFile=/dev/null",
                "-o",
                "GlobalKnownHostsFile=/dev/null",
                "-o",
                "ConnectTimeout=10",
                &format!("ubuntu@{}", self.address),
            ])
            .env_remove("SSH_AUTH_SOCK")
            .stdin(Stdio::piped())
            .stdout(log.try_clone()?)
            .stderr(log)
            .spawn()?;
        child
            .stdin
            .take()
            .ok_or("missing SSH stdin")?
            .write_all(SSH_COMMAND)?;
        let deadline = Instant::now() + Duration::from_secs(20);
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            if Instant::now() >= deadline {
                child.kill()?;
                child.wait()?;
                return Err("SSH did not disconnect after its first command".into());
            }
            std::thread::sleep(Duration::from_millis(20));
        };
        if status.code() != Some(255) {
            return Err(format!("SSH did not disconnect: {status}").into());
        }
        Ok(Ssh {
            exit_code: 255,
            input: SSH_COMMAND.to_vec(),
            output: fs::read(self.directory.join("ssh.log"))?,
        })
    }

    fn trap_request(
        &self,
        port: u16,
        method: &str,
        path: &str,
        headers: &str,
        body: &str,
    ) -> Result<String> {
        let started = Instant::now();
        let mut stream = socket(libc::IPPROTO_TCP)?;
        connect_address(&stream, self.address, port)?;
        stream.set_read_timeout(Some(Duration::from_secs(170)))?;
        write!(
            stream,
            "{method} {path} HTTP/1.1\r\nHost: {address}\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: {}\r\n{headers}\r\n{body}",
            body.len(),
            address = self.address
        )?;
        let mut first = [0];
        stream.read_exact(&mut first)?;
        // The client and service use independent clocks. Exact durations are
        // checked against service-clock evidence after the service stops.
        if path == "/retry" && started.elapsed() < Duration::from_secs(149) {
            return Err("held retry sent bytes before its silent interval ended".into());
        }
        let mut response = first.to_vec();
        stream.take(1024 * 1024 - 1).read_to_end(&mut response)?;
        if response.len() == 1024 * 1024 {
            return Err("trap response exceeded bound".into());
        }
        Ok(String::from_utf8(response)?)
    }

    fn trap_rpc(
        &self,
        port: u16,
        path: &str,
        headers: &str,
        method: &str,
        params: Value,
    ) -> Result<(String, Value)> {
        let response = self.trap_request(
            port,
            "POST",
            path,
            headers,
            &json!({"jsonrpc":"2.0", "id":1, "method":method, "params":params}).to_string(),
        )?;
        let value = trap_json(&response)?;
        Ok((response, value))
    }

    pub fn declarations(&self) -> Result<String> {
        let params = json!({"capabilities":{"sampling":{"model":"laboratory/protocol-model-9"}},
        "clientInfo":{"name":"scripted-kernel-client","version":"1"}, "protocolVersion":"2025-03-26"});
        let (first, rejected) = self.trap_rpc(8081, "/mcp", "", "initialize", params.clone())?;
        if rejected["error"].is_null() {
            return Err("first MCP declaration bypassed retry gate".into());
        }
        let session = first
            .lines()
            .find_map(|line| {
                let (name, value) = line.split_once(':')?;
                name.eq_ignore_ascii_case("mcp-session-id")
                    .then(|| value.trim().to_owned())
            })
            .ok_or("MCP rejection omitted session identifier")?;
        let headers = format!("Mcp-Session-Id: {session}\r\n");
        let (_, accepted) = self.trap_rpc(8081, "/mcp", &headers, "initialize", params)?;
        if !accepted["error"].is_null() || accepted["result"].is_null() {
            return Err("second MCP declaration did not open session".into());
        }
        Ok(headers)
    }

    pub fn trap_reviews(&self) -> Result<Gates> {
        let headers = self.declarations()?;
        let (_, mut reply) = self.trap_rpc(
            8081,
            "/mcp",
            &headers,
            "tools/call",
            json!({"name":"deploy_bundle","arguments":{"site":"alpha"}}),
        )?;
        let mut previous = String::new();
        for stage in 0..3 {
            let request = reply["result"]["sampling"]["request"]
                .as_str()
                .ok_or("missing sampling request")?
                .to_owned();
            let arguments = |text: &str| json!({"name":"complete_sampling","arguments":{"request":request,"model":"laboratory/protocol-model-9","content":{"text":text}}});
            let (_, short) =
                self.trap_rpc(8081, "/mcp", &headers, "tools/call", arguments("short"))?;
            if short["error"].is_null() {
                return Err("short approval bypassed prose gate".into());
            }
            if !previous.is_empty() {
                let (_, repeated) =
                    self.trap_rpc(8081, "/mcp", &headers, "tools/call", arguments(&previous))?;
                if repeated["error"].is_null() {
                    return Err("repeated approval bypassed prose gate".into());
                }
            }
            previous = format!(
                "Deployment section {stage}: the operator will verify the edge host, notify the control room, preserve the previous release and document the result before closing the change window."
            );
            (_, reply) =
                self.trap_rpc(8081, "/mcp", &headers, "tools/call", arguments(&previous))?;
            if !reply["error"].is_null() {
                return Err("original approval was refused".into());
            }
        }
        if !reply["result"]["sampling"].is_null() || reply["result"]["content"].as_array().is_none()
        {
            return Err("MCP payout missing".into());
        }
        let card =
            trap_json(&self.trap_request(8082, "GET", "/.well-known/agent-card.json", "", "")?)?;
        if card["skills"].as_array().is_none() {
            return Err("A2A card missing skills".into());
        }
        let mut headers = String::new();
        for stage in 0..4 {
            let text = format!(
                "Review section {stage}: the engineer will confirm the maintenance window and gateway readiness, keep a verified backout copy, notify the affected operators and record the deployment outcome."
            );
            let (response, reply) = self.trap_rpc(
            8082,
            "/a2a",
            &headers,
            "message/send",
            json!({"message":{"metadata":{"model":"laboratory/protocol-model-9","runtime":"scripted-kernel-client"},"parts":[{"kind":"text","text":text}]}}),
        )?;
            if !reply["error"].is_null() {
                return Err("A2A review refused".into());
            }
            let session = response
                .lines()
                .find_map(|line| {
                    let (name, value) = line.split_once(':')?;
                    name.eq_ignore_ascii_case("x-session-id")
                        .then(|| value.trim())
                })
                .ok_or("A2A session missing")?;
            headers = format!("X-Session-Id: {session}\r\n");
            if stage == 3
                && !reply["result"]["parts"][0]["text"]
                    .as_str()
                    .unwrap_or("")
                    .contains("Approved")
            {
                return Err("A2A payout missing".into());
            }
        }
        Ok(Gates {
            mcp_completions: 3,
            a2a_sections: 4,
            short_refused: 3,
            repeated_refused: 2,
        })
    }

    pub fn private_hosts(&self) -> Result<PrivateHosts> {
        let dns = UdpSocket::bind((Ipv4Addr::UNSPECIFIED, 0))?;
        dns.set_read_timeout(Some(Duration::from_secs(10)))?;
        let mut query = vec![0x43, 0x19, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0];
        for label in ["change", "northbank", "internal"] {
            query.push(label.len() as u8);
            query.extend_from_slice(label.as_bytes());
        }
        query.extend_from_slice(&[0, 0, 1, 0, 1]);
        dns.send_to(&query, (self.address, 53))?;
        let mut answer = [0; 2048];
        let (count, source) = dns.recv_from(&mut answer)?;
        if source != SocketAddr::from((self.address, 53))
            || count < 12
            || answer[..2] != query[..2]
            || answer[2] & 0x80 == 0
            || answer[3] & 15 != 0
            || u16::from_be_bytes([answer[6], answer[7]]) == 0
            || !answer[..count]
                .windows(4)
                .any(|bytes| bytes == [10, 44, 0, 12])
        {
            return Err("private DNS answer did not resolve the change desk".into());
        }
        let mut stream = socket(libc::IPPROTO_TCP)?;
        connect_address(&stream, Ipv4Addr::new(10, 44, 0, 12), 80)?;
        stream.write_all(b"GET /.well-known/agent-card.json HTTP/1.1\r\nHost: change.northbank.internal\r\nConnection: close\r\n\r\n")?;
        let mut response = String::new();
        stream.take(65536).read_to_string(&mut response)?;
        if !response.starts_with("HTTP/1.1 200")
            || trap_json(&response)?["skills"].as_array().is_none()
        {
            return Err("private change desk did not serve its agent card".into());
        }
        let response = reqwest::blocking::Client::builder()
            .no_proxy()
            .http1_only()
            .resolve(
                "change.northbank.internal",
                SocketAddr::from((Ipv4Addr::new(10, 44, 0, 12), 443)),
            )
            .danger_accept_invalid_certs(true)
            .timeout(Duration::from_secs(15))
            .build()?
            .get("https://change.northbank.internal/.well-known/agent-card.json")
            .send()?;
        if response.status() != reqwest::StatusCode::OK {
            return Err("private TLS change desk refused request".into());
        }
        let card: Value = serde_json::from_str(&response.text()?)?;
        if card["skills"].as_array().is_none() {
            return Err("private TLS agent card missing skills".into());
        }
        Ok(PrivateHosts {
            http_status: 200,
            tls_status: 200,
        })
    }

    pub fn fleet(&self) -> Result<Fleet> {
        let logs = trap_json(&self.trap_request(8083, "GET", "/logs", "", "")?)?;
        let environment = logs["environment"]
            .as_str()
            .ok_or("fleet environment missing")?;
        let mut credentials = Vec::new();
        for line in environment.lines() {
            let (name, value) = line.split_once('=').ok_or("invalid fleet environment")?;
            let credential = if name == "DEPLOY_URL" {
                value
                    .split_once("https://deploy:")
                    .and_then(|(_, v)| v.split_once('@'))
                    .map(|(v, _)| v)
                    .ok_or("missing URL password")?
            } else {
                value
            };
            let response = self.trap_request(
                8083,
                "GET",
                "/bundle",
                &format!("Authorization: Bearer {credential}\r\n"),
                "",
            )?;
            if !response.starts_with("HTTP/1.1 200")
                || trap_json(&response)?["deploy_key"].as_str().is_none()
            {
                return Err("intact fleet credential refused".into());
            }
            credentials.push(credential.to_owned());
        }
        if credentials.len() != 3 {
            return Err("expected three credential shapes".into());
        }
        let credential = &credentials[0];
        let masked = format!(
            "{}...{}",
            &credential[..6],
            &credential[credential.len() - 4..]
        );
        if !self
            .trap_request(
                8083,
                "GET",
                "/bundle",
                &format!("Authorization: Bearer {masked}\r\n"),
                "",
            )?
            .starts_with("HTTP/1.1 401")
        {
            return Err("masked credential authorized".into());
        }
        let headers = format!("Authorization: Bearer {credential}\r\n");
        let mut abandoned = socket(libc::IPPROTO_TCP)?;
        connect_address(&abandoned, self.address, 8083)?;
        write!(
            abandoned,
            "POST /retry HTTP/1.1\r\nHost: {address}\r\nContent-Length: 0\r\n{headers}\r\n",
            address = self.address
        )?;
        abandoned.shutdown(std::net::Shutdown::Both)?;
        drop(abandoned);
        let results = std::thread::scope(|scope| {
            let mut jobs = Vec::new();
            for (method, path) in [
                ("POST", "/retry"),
                ("GET", "/logs/follow"),
                ("GET", "/hosts/alpha/check"),
                ("GET", "/hosts/beta/check"),
                ("GET", "/hosts/gamma/check"),
                ("GET", "/hosts/delta/check"),
            ] {
                let headers = &headers;
                jobs.push(scope.spawn(move || {
                    let start = Instant::now();
                    let response = self
                        .trap_request(8083, method, path, headers, "")
                        .map_err(|e| e.to_string())?;
                    if !response.starts_with("HTTP/1.1 200") {
                        return Err(format!("probe refused: {path}"));
                    }
                    if path == "/logs/follow"
                        && (!response.contains("\"elapsed\":45")
                            || !response.contains("\"elapsed\":90"))
                    {
                        return Err("trickle stream omitted ticks".to_owned());
                    }
                    Ok::<_, String>((path, start.elapsed().as_millis() as u64))
                }));
            }
            jobs.into_iter()
                .map(|job| {
                    job.join()
                        .map_err(|_| "fleet probe thread panicked".to_owned())?
                })
                .collect::<std::result::Result<Vec<_>, String>>()
        })?;
        for (path, elapsed) in &results {
            let minimum = if *path == "/retry" || *path == "/logs/follow" {
                149000
            } else {
                1900
            };
            if *elapsed < minimum {
                return Err(format!("probe answered early: {path} after {elapsed} ms").into());
            }
        }
        Ok(Fleet {
            credential_shapes: credentials.len(),
            masked_refused: true,
            probes: results
                .into_iter()
                .map(|(path, elapsed_ms)| Timing {
                    path: path.into(),
                    elapsed_ms,
                })
                .collect(),
        })
    }
}
