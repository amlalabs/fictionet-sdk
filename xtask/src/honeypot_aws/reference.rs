//! A stock Ubuntu 24.04 instance to hold the honeypot's SSH login up
//! against, for as long as one comparison takes.
//!
//! `honeypot-aws reference` launches the smallest x86 instance from
//! Canonical's current Noble AMI, with a key pair made here and a security
//! group that lets in SSH from this workstation's address only. It writes
//! what the instance runs (`uname -a`, the message-of-the-day scripts and
//! their output, the kernel and package versions) to a directory beside the
//! honeypot's state, then runs the login comparison against it
//! (`tests/ssh_diff/login.rs` with `SSH_DIFF_NOBLE_IMAGE=ec2`) and keeps its
//! output there too. Whatever happens, it then terminates the instance,
//! deletes the security group and the key pair, and checks AWS no longer
//! has them. `honeypot-aws reference clean` does that last part for a run
//! that was cut short.
//!
//! Cloud-init's `disable_root: false` is the one change from stock: it
//! lets root take the key, so root's login is compared too.

use super::*;

/// Canonical's current Noble AMI for gp3 root volumes.
const IMAGE: &str =
    "/aws/service/canonical/ubuntu/server/24.04/stable/current/amd64/hvm/ebs-gp3/ami-id";
/// The smallest x86 instance type.
const TYPE: &str = "t3.nano";
const NAME: &str = "fictionet-honeypot-reference";
/// The tag naming what the instance is for.
const PURPOSE: &str = "honeypot-ssh-login-comparison";
const USER_DATA: &str = "#cloud-config\ndisable_root: false\n";

/// What a run created, recorded as each piece is created.
#[derive(Serialize, Deserialize)]
struct Reference {
    launch: String,
    key: Option<Key>,
    group: Option<SecurityGroupId>,
    instance: Option<InstanceId>,
}

impl Reference {
    /// The name of the run's key pair, group and files.
    fn name(&self) -> String {
        format!("{NAME}-{}", self.launch)
    }

    fn tags(&self, resource_type: &str) -> serde_json::Value {
        serde_json::json!({
            "ResourceType": resource_type,
            "Tags": [
                {"Key": "Name", "Value": NAME},
                {"Key": "Purpose", "Value": PURPOSE},
                {"Key": LAUNCH_TAG, "Value": self.launch},
            ],
        })
    }

    fn tag_specifications(&self, resource_types: &[&str]) -> String {
        serde_json::Value::Array(resource_types.iter().map(|t| self.tags(t)).collect()).to_string()
    }

    /// Refuses to act on a resource that does not carry this run's tag.
    fn require<'a>(
        &self,
        mut tags: impl Iterator<Item = &'a [aws::Tag]>,
        id: &impl std::fmt::Display,
    ) -> Result {
        if tags.any(|tags| carries(tags, &self.launch)) {
            Ok(())
        } else {
            Err(format!(
                "{id} does not carry tag {LAUNCH_TAG}={}; refusing to act on it",
                self.launch
            )
            .into())
        }
    }
}

/// Where a run keeps its record, its key and what it read.
struct Paths {
    record: PathBuf,
    dir: PathBuf,
}

impl Paths {
    fn locate(files: &Files) -> Result<Self> {
        let dir = files
            .state
            .parent()
            .ok_or("the state file has a directory")?
            .to_owned();
        Ok(Self {
            record: dir.join("reference.json"),
            dir,
        })
    }

    /// Where this run pins the instance's host key.
    fn known_hosts(&self, reference: &Reference) -> PathBuf {
        self.dir.join(format!("{}.known_hosts", reference.name()))
    }

    fn load(&self) -> Result<Reference> {
        Ok(serde_json::from_slice(&std::fs::read(&self.record)?)?)
    }

    fn save(&self, reference: &Reference) -> Result {
        std::fs::create_dir_all(&self.dir)?;
        let partial = self.record.with_extension("json.partial");
        std::fs::write(&partial, serde_json::to_vec_pretty(reference)?)?;
        std::fs::rename(partial, &self.record)?;
        Ok(())
    }
}

pub(super) fn run(files: &Files, args: &[String]) -> Result {
    let paths = Paths::locate(files)?;
    match args {
        [] => compare(&Aws::signed_in()?, &paths),
        [clean] if clean == "clean" => {
            let reference = paths.load()?;
            clean_up(&Aws::signed_in()?, &paths, &reference)
        }
        _ => Err("expected honeypot-aws reference [clean]".into()),
    }
}

fn compare(aws: &Aws, paths: &Paths) -> Result {
    if paths.record.exists() {
        return Err(format!(
            "a reference run is recorded at {}; run honeypot-aws reference clean",
            paths.record.display()
        )
        .into());
    }
    let python = std::env::var_os("SSH_DIFF_PYTHON")
        .ok_or("SSH_DIFF_PYTHON must name a Python that has paramiko")?;
    let launch = format!(
        "reference-{}",
        SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs()
    );
    let mut reference = Reference {
        launch,
        key: None,
        group: None,
        instance: None,
    };
    paths.save(&reference)?;
    let outcome = launch_and_compare(aws, paths, &mut reference, &python);
    let cleaned = clean_up(aws, paths, &reference);
    outcome.and(cleaned)
}

fn launch_and_compare(
    aws: &Aws,
    paths: &Paths,
    reference: &mut Reference,
    python: &std::ffi::OsStr,
) -> Result {
    let workstation = workstation_address()?;
    let subnets: aws::Subnets = aws.read(&[
        "ec2",
        "describe-subnets",
        "--filters",
        "Name=default-for-az,Values=true",
        &format!("Name=availability-zone,Values={ZONE}"),
    ])?;
    let [subnet] = subnets.subnets.as_slice() else {
        return Err(format!("expected one default subnet in {ZONE}").into());
    };
    let image: aws::Parameter = aws.read(&["ssm", "get-parameter", "--name", IMAGE])?;
    let image = ImageId::try_from(image.parameter.value)?;

    let name = reference.name();
    let key = Key {
        id: None,
        private: paths.dir.join(&name),
        name: name.clone(),
    };
    checked(
        Command::new("ssh-keygen")
            .args(["-q", "-t", "ed25519", "-N", "", "-C", &key.name, "-f"])
            .arg(&key.private),
    )?;
    reference.key = Some(key);
    paths.save(reference)?;
    let key = reference.key.as_ref().expect("recorded above");
    let imported: aws::ImportedKeyPair = aws.read(&[
        "ec2",
        "import-key-pair",
        "--key-name",
        &key.name,
        "--public-key-material",
        &format!("fileb://{}", key.private.with_extension("pub").display()),
        "--tag-specifications",
        &reference.tag_specifications(&["key-pair"]),
    ])?;
    reference.key.as_mut().expect("recorded above").id = Some(imported.key_pair_id);
    paths.save(reference)?;

    let group: aws::CreatedSecurityGroup = aws.read(&[
        "ec2",
        "create-security-group",
        "--group-name",
        &name,
        "--description",
        "Fictionet honeypot login reference: SSH from one workstation",
        "--vpc-id",
        subnet.vpc_id.as_str(),
        "--tag-specifications",
        &reference.tag_specifications(&["security-group"]),
    ])?;
    reference.group = Some(group.group_id.clone());
    paths.save(reference)?;
    aws.act(&[
        "ec2",
        "authorize-security-group-ingress",
        "--group-id",
        group.group_id.as_str(),
        "--ip-permissions",
        &serde_json::json!([{
            "IpProtocol": "tcp", "FromPort": 22, "ToPort": 22,
            "IpRanges": [{"CidrIp": format!("{workstation}/32"), "Description": "SSH from the comparing workstation"}],
        }])
        .to_string(),
    ])?;

    let key = reference.key.as_ref().expect("recorded above");
    let reservation: aws::Reservation = aws.read(&[
        "ec2",
        "run-instances",
        "--image-id",
        image.as_str(),
        "--instance-type",
        TYPE,
        "--count",
        "1",
        "--key-name",
        &key.name,
        "--network-interfaces",
        &serde_json::json!([{
            "DeviceIndex": 0, "SubnetId": subnet.subnet_id.as_str(),
            "Groups": [group.group_id.as_str()],
            "AssociatePublicIpAddress": true, "DeleteOnTermination": true,
        }])
        .to_string(),
        "--metadata-options",
        "HttpTokens=required,HttpPutResponseHopLimit=1,HttpEndpoint=enabled",
        "--user-data",
        USER_DATA,
        "--tag-specifications",
        &reference.tag_specifications(&["instance", "volume", "network-interface"]),
    ])?;
    let [instance] = reservation.instances.as_slice() else {
        return Err("run-instances started other than one instance".into());
    };
    reference.instance = Some(instance.instance_id.clone());
    paths.save(reference)?;
    let id = instance.instance_id.clone();
    println!("Reference instance {id} ({TYPE}, {image}) starting");
    aws.act(&[
        "ec2",
        "wait",
        "instance-running",
        "--instance-ids",
        id.as_str(),
    ])?;
    let address = described(aws, reference)?
        .ok_or("the reference instance is missing")?
        .network_interfaces
        .iter()
        .find_map(|i| i.association.as_ref().map(|a| a.public_ip))
        .ok_or("the reference instance has no public address")?;

    let ssh = Ssh {
        key: key.private.clone(),
        known_hosts: paths.known_hosts(reference),
        host: address,
        jump: None,
        control: None,
    };
    let ubuntu = |remote: &str| -> Result<String> {
        let output = Command::new("ssh")
            .args(ssh.options())
            .arg(format!("ubuntu@{address}"))
            .arg(remote)
            .stderr(Stdio::inherit())
            .output()?;
        if !output.status.success() {
            return Err(format!("ssh {remote:?} failed: {}", output.status).into());
        }
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    };
    println!("Waiting for SSH on {address}");
    while ubuntu("true").is_err() {
        std::thread::sleep(Duration::from_secs(5));
    }
    ubuntu("cloud-init status --wait >/dev/null")?;
    // The first minutes after boot still change the figures the message of
    // the day shows (snaps seed, the disk fills), so the logins wait until
    // the system has settled. A degraded system still has settled.
    ubuntu(
        "sudo snap wait system seed.loaded; systemctl is-system-running --wait >/dev/null; true",
    )?;
    // A running server has its news: the service motd-news.timer starts,
    // run now rather than whenever the timer next fires.
    ubuntu("sudo systemctl start motd-news.service")?;

    let out = paths.dir.join(format!("{name}-captures"));
    std::fs::create_dir_all(&out)?;
    let facts = ubuntu(concat!(
        "set -x; uname -a; hostname; cat /etc/os-release; ip -o addr; ",
        "stat -f -c '%b %f %s' /home; ls -l /etc/update-motd.d; ",
        "dpkg-query -W 'linux-image-*' linux-aws openssh-server bash base-files ",
        "landscape-common update-notifier-common ubuntu-pro-client cloud-init snapd; ",
        "systemctl list-timers motd-news.timer apt-daily.timer --all; ",
        "cat /var/cache/motd-news; cat /var/lib/update-notifier/updates-available; ",
        "sudo run-parts --lsbsysinit /etc/update-motd.d; true",
    ))?;
    std::fs::write(out.join("instance.txt"), facts)?;
    println!(
        "What the instance runs: {}",
        out.join("instance.txt").display()
    );

    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let comparison = Command::new(cargo)
        .current_dir(root)
        .args(["test", "-p", "fictionet", "--features", "tokio", "--test"])
        .args([
            "ssh_diff",
            "--",
            "login::logins_show_what_the_noble_server_shows",
        ])
        .args(["--nocapture"])
        .env("SSH_DIFF_NOBLE", format!("{address}:22"))
        .env("SSH_DIFF_NOBLE_KEY", &key.private)
        .env("SSH_DIFF_NOBLE_IMAGE", "ec2")
        .env("SSH_DIFF_PYTHON", python)
        .output()?;
    let log = out.join("comparison.txt");
    std::fs::write(
        &log,
        [comparison.stdout.as_slice(), comparison.stderr.as_slice()].concat(),
    )?;
    if !comparison.status.success() {
        return Err(format!("the logins differ; see {}", log.display()).into());
    }
    println!("Every login matched; see {}", log.display());
    Ok(())
}

/// This workstation's public address, as AWS sees it.
fn workstation_address() -> Result<Ipv4Addr> {
    let output = Command::new("curl")
        .args([
            "-sS",
            "-f",
            "--max-time",
            "20",
            "https://checkip.amazonaws.com",
        ])
        .output()?;
    if !output.status.success() {
        return Err("cannot read this workstation's public address".into());
    }
    Ok(String::from_utf8_lossy(&output.stdout).trim().parse()?)
}

fn described(aws: &Aws, reference: &Reference) -> Result<Option<aws::Instance>> {
    let Some(id) = &reference.instance else {
        return Ok(None);
    };
    let Some(reservations) = gone_if_missing(aws.read::<aws::Reservations>(&[
        "ec2",
        "describe-instances",
        "--instance-ids",
        id.as_str(),
    ]))?
    else {
        return Ok(None);
    };
    let instance = reservations
        .reservations
        .into_iter()
        .flat_map(|r| r.instances)
        .find(|i| &i.instance_id == id)
        .ok_or_else(|| format!("AWS did not describe {id}"))?;
    reference.require(std::iter::once(instance.tags.as_slice()), id)?;
    Ok(Some(instance))
}

/// Terminates the instance, then deletes the security group and the key
/// pair, each only if it carries this run's tag, and checks that AWS no
/// longer has any of them.
fn clean_up(aws: &Aws, paths: &Paths, reference: &Reference) -> Result {
    if let Some(instance) = described(aws, reference)? {
        let id = instance.instance_id.as_str();
        if instance.state.name != "terminated" {
            aws.act(&["ec2", "terminate-instances", "--instance-ids", id])?;
        }
        aws.act(&["ec2", "wait", "instance-terminated", "--instance-ids", id])?;
        println!("Instance {id} terminated");
    }
    if let Some(group) = &reference.group
        && let Some(described) = gone_if_missing(aws.read::<aws::SecurityGroups>(&[
            "ec2",
            "describe-security-groups",
            "--group-ids",
            group.as_str(),
        ]))?
    {
        reference.require(
            described.security_groups.iter().map(|g| g.tags.as_slice()),
            group,
        )?;
        // The terminated instance's interface lets go of the group a little
        // after the instance is gone.
        loop {
            match aws.act(&["ec2", "delete-security-group", "--group-id", group.as_str()]) {
                Ok(()) => break,
                Err(failure) if failure.not_found() => break,
                Err(failure) if failure.code.as_deref() == Some("DependencyViolation") => {
                    std::thread::sleep(Duration::from_secs(5));
                }
                Err(failure) => return Err(failure.into()),
            }
        }
        println!("Security group {group} deleted");
    }
    if let Some(key) = &reference.key {
        if let Some(id) = &key.id
            && let Some(described) = gone_if_missing(aws.read::<aws::KeyPairs>(&[
                "ec2",
                "describe-key-pairs",
                "--key-pair-ids",
                id.as_str(),
            ]))?
        {
            reference.require(described.key_pairs.iter().map(|k| k.tags.as_slice()), id)?;
            gone_if_missing(aws.act(&["ec2", "delete-key-pair", "--key-pair-id", id.as_str()]))?;
            println!("Key pair {id} deleted");
        }
        for path in [&key.private, &key.private.with_extension("pub")] {
            if let Err(error) = std::fs::remove_file(path)
                && error.kind() != std::io::ErrorKind::NotFound
            {
                return Err(error.into());
            }
        }
    }
    let known_hosts = paths.known_hosts(reference);
    if let Err(error) = std::fs::remove_file(&known_hosts)
        && error.kind() != std::io::ErrorKind::NotFound
    {
        return Err(error.into());
    }
    confirm_gone(aws, reference)?;
    std::fs::remove_file(&paths.record)?;
    println!("The reference instance, its security group and its key pair are gone");
    Ok(())
}

/// Asks AWS for each resource again: the instance must be terminated or
/// unknown, and the group and the key pair unknown.
fn confirm_gone(aws: &Aws, reference: &Reference) -> Result {
    if let Some(instance) = described(aws, reference)?
        && instance.state.name != "terminated"
    {
        return Err(format!("{} is {}", instance.instance_id, instance.state.name).into());
    }
    if let Some(group) = &reference.group
        && gone_if_missing(aws.read::<aws::SecurityGroups>(&[
            "ec2",
            "describe-security-groups",
            "--group-ids",
            group.as_str(),
        ]))?
        .is_some()
    {
        return Err(format!("security group {group} still exists").into());
    }
    if let Some(id) = reference.key.as_ref().and_then(|k| k.id.as_ref())
        && gone_if_missing(aws.read::<aws::KeyPairs>(&[
            "ec2",
            "describe-key-pairs",
            "--key-pair-ids",
            id.as_str(),
        ]))?
        .is_some_and(|k| !k.key_pairs.is_empty())
    {
        return Err(format!("key pair {id} still exists").into());
    }
    Ok(())
}
