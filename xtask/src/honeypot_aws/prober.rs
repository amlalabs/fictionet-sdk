//! A private, disposable kernel client, owned by the honeypot launch.

use super::*;
use aws::SecurityGroupRuleId;

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Probe {
    key: Option<Key>,
    group: Option<SecurityGroupId>,
    pub interface: Option<DataInterface>,
    pub instance: Option<InstanceId>,
    pub address: Option<Ipv4Addr>,
    rules: Vec<Rule>,
    restore_source_dest: bool,
}

impl State {
    fn probe(&self) -> Result<&Probe> {
        self.probe
            .as_ref()
            .ok_or_else(|| "no prober recorded".into())
    }

    fn record_probe(&mut self, files: &Files, change: impl FnOnce(&mut Probe)) -> Result {
        let probe = self.probe.as_mut().ok_or("no prober recorded")?;
        change(probe);
        files.save(self)
    }
}

/// A security group rule a command created and must remove again.
#[derive(Serialize, Deserialize)]
pub(super) struct Rule {
    pub id: SecurityGroupRuleId,
    pub group: SecurityGroupId,
    pub direction: Direction,
}

impl Rule {
    /// Revokes the rule after checking that AWS still reports it, with this
    /// launch's tag, in its recorded group and direction. A rule AWS no
    /// longer knows is already gone.
    pub(super) fn revoke(&self, aws: &Aws, state: &State) -> Result {
        let described: Option<aws::SecurityGroupRules> = gone_if_missing(aws.read(&[
            "ec2",
            "describe-security-group-rules",
            "--security-group-rule-ids",
            self.id.as_str(),
        ]))?;
        let Some(described) = described else {
            return Ok(());
        };
        require_tag(
            described
                .security_group_rules
                .iter()
                .map(|r| r.tags.as_slice()),
            state,
            &self.id,
        )?;
        if !described.security_group_rules.iter().any(|r| {
            r.security_group_rule_id == self.id
                && r.group_id == self.group
                && r.is_egress == matches!(self.direction, Direction::Egress)
        }) {
            return Err(
                "recorded rule no longer belongs to its recorded group and direction".into(),
            );
        }
        require_group(aws, state, &self.group)?;
        gone_if_missing(aws.act(&[
            "ec2",
            self.direction.revoke(),
            "--group-id",
            self.group.as_str(),
            "--security-group-rule-ids",
            self.id.as_str(),
        ]))?;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub(super) enum Direction {
    Ingress,
    Egress,
}

impl Direction {
    pub(super) fn authorize(self) -> &'static str {
        match self {
            Self::Ingress => "authorize-security-group-ingress",
            Self::Egress => "authorize-security-group-egress",
        }
    }
    pub(super) fn revoke(self) -> &'static str {
        match self {
            Self::Ingress => "revoke-security-group-ingress",
            Self::Egress => "revoke-security-group-egress",
        }
    }
}

#[derive(Debug, PartialEq, Serialize, Deserialize)]
pub(super) enum Protocol {
    #[serde(rename = "-1")]
    All,
    #[serde(rename = "tcp")]
    Tcp,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "PascalCase")]
struct Permission {
    ip_protocol: Protocol,
    #[serde(skip_serializing_if = "Option::is_none")]
    from_port: Option<u16>,
    #[serde(skip_serializing_if = "Option::is_none")]
    to_port: Option<u16>,
    user_id_group_pairs: Vec<GroupPair>,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "PascalCase")]
struct GroupPair {
    group_id: SecurityGroupId,
}

fn permission(peer: &SecurityGroupId, port: Option<u16>) -> Permission {
    Permission {
        ip_protocol: if port.is_some() {
            Protocol::Tcp
        } else {
            Protocol::All
        },
        from_port: port,
        to_port: port,
        user_id_group_pairs: vec![GroupPair {
            group_id: peer.clone(),
        }],
    }
}

fn allow(
    aws: &Aws,
    files: &Files,
    state: &mut State,
    group: &SecurityGroupId,
    peer: &SecurityGroupId,
    direction: Direction,
    port: Option<u16>,
) -> Result {
    require_group(aws, state, group)?;
    require_group(aws, state, peer)?;
    let created: aws::SecurityGroupRules = aws.read(&[
        "ec2",
        direction.authorize(),
        "--group-id",
        group.as_str(),
        "--ip-permissions",
        &serde_json::to_string(&[permission(peer, port)])?,
        "--tag-specifications",
        &tag_specification("security-group-rule", &state.name("probe"), &state.launch),
    ])?;
    state.record_probe(files, |probe| {
        for rule in created.security_group_rules {
            probe.rules.push(Rule {
                id: rule.security_group_rule_id,
                group: group.clone(),
                direction,
            });
        }
    })
}

pub(super) fn ssh(state: &State, files: &Files) -> Result<Ssh> {
    let probe = state.probe()?;
    Ok(Ssh {
        key: probe.key.as_ref().ok_or("no prober key")?.private.clone(),
        known_hosts: files.known_hosts.with_file_name("probe_known_hosts"),
        host: probe.address.ok_or("no prober address")?,
        jump: Some(Box::new(state.ssh(files)?)),
        control: None,
    })
}

pub(super) fn launch(aws: &Aws, files: &Files) -> Result {
    let mut state = files.load()?;
    if state.probe.is_some() {
        return Err("a prober is already recorded; terminate it first".into());
    }
    let instance = described(aws, &state)?.ok_or("honeypot is missing")?;
    if instance.state.name != "running" {
        return Err("start the honeypot first".into());
    }
    let management = state
        .management_group
        .clone()
        .ok_or("missing management group")?;
    let data_group = state.data_group.clone().ok_or("missing data group")?;
    let data_id = state
        .data_interface
        .as_ref()
        .ok_or("missing data interface")?
        .id
        .clone();
    require_group(aws, &state, &management)?;
    require_group(aws, &state, &data_group)?;
    require_interface(aws, &state, &data_id)?;
    let described: aws::SecurityGroups = aws.read(&[
        "ec2",
        "describe-security-groups",
        "--group-ids",
        data_group.as_str(),
    ])?;
    if described
        .security_groups
        .iter()
        .any(|g| !g.ip_permissions.is_empty() || !g.ip_permissions_egress.is_empty())
    {
        return Err("private qualification requires an empty honeypot data security group".into());
    }
    state.probe = Some(Probe::default());
    files.save(&state)?;
    let key = key_location(files, &state, "probe-key");
    let key_name = key.name.clone();
    state.record_probe(files, |probe| probe.key = Some(key))?;
    let key = state.probe()?.key.as_ref().ok_or("no prober key")?;
    let key_id = import_key(aws, &state, key)?;
    state.record_probe(files, |probe| {
        probe.key.as_mut().expect("key recorded before import").id = Some(key_id);
    })?;
    let key = state.probe()?.key.as_ref().ok_or("no prober key")?;
    require_key(aws, &state, key)?;
    let group = security_group(aws, &state, "probe")?;
    state.record_probe(files, |probe| probe.group = Some(group.clone()))?;
    allow(
        aws,
        files,
        &mut state,
        &group,
        &management,
        Direction::Ingress,
        Some(22),
    )?;
    allow(
        aws,
        files,
        &mut state,
        &group,
        &data_group,
        Direction::Ingress,
        None,
    )?;
    allow(
        aws,
        files,
        &mut state,
        &data_group,
        &group,
        Direction::Ingress,
        None,
    )?;
    allow(
        aws,
        files,
        &mut state,
        &data_group,
        &group,
        Direction::Egress,
        None,
    )?;
    // Save the restoration obligation before changing the interface.
    state.record_probe(files, |probe| probe.restore_source_dest = true)?;
    aws.act(&[
        "ec2",
        "modify-network-interface-attribute",
        "--network-interface-id",
        data_id.as_str(),
        "--source-dest-check",
        "Value=false",
    ])?;
    let interface = create_interface(aws, &state, &group, "probe-data")?;
    let user_data = FirstBoot {
        data_mac: interface.mac.clone(),
    }
    .user_data();
    state.record_probe(files, |probe| probe.interface = Some(interface))?;
    let image: aws::Parameter = aws.read(&["ssm", "get-parameter", "--name", IMAGE_PARAMETER])?;
    let image = ImageId::try_from(image.parameter.value)?;
    let tags: Vec<serde_json::Value> = ["instance", "volume", "network-interface"]
        .into_iter()
        .flat_map(|kind| {
            serde_json::from_str::<Vec<serde_json::Value>>(&tag_specification(
                kind,
                &state.name("probe"),
                &state.launch,
            ))
            .expect("tag specification")
        })
        .collect();
    let reservation: aws::Reservation = aws.read(&[
        "ec2", "run-instances", "--image-id", image.as_str(), "--instance-type", "t3.small", "--count", "1",
        "--key-name", &key_name, "--network-interfaces",
        &serde_json::json!([{"DeviceIndex":0,"SubnetId":state.subnet,"Groups":[group],"AssociatePublicIpAddress":false,"DeleteOnTermination":true}]).to_string(),
        "--metadata-options", "HttpTokens=required,HttpPutResponseHopLimit=1,HttpEndpoint=enabled",
        "--credit-specification", "CpuCredits=standard",
        "--user-data", &user_data, "--tag-specifications", &serde_json::to_string(&tags)?,
    ])?;
    let [instance] = reservation.instances.as_slice() else {
        return Err("expected one prober instance".into());
    };
    let id = instance.instance_id.clone();
    state.record_probe(files, |probe| probe.instance = Some(id.clone()))?;
    described_instance(aws, &state, &id)?.ok_or("prober disappeared")?;
    aws.act(&[
        "ec2",
        "wait",
        "instance-running",
        "--instance-ids",
        id.as_str(),
    ])?;
    let instance = described_instance(aws, &state, &id)?.ok_or("prober disappeared")?;
    let primary = instance
        .network_interfaces
        .iter()
        .find(|i| i.attachment.as_ref().is_some_and(|a| a.device_index == 0))
        .ok_or("prober has no primary interface")?;
    state.record_probe(files, |probe| {
        probe.address = Some(primary.private_ip_address)
    })?;
    let ssh = ssh(&state, files)?;
    ssh.wait()?;
    let interface = state
        .probe()?
        .interface
        .as_ref()
        .ok_or("no prober interface")?;
    attach_interface(aws, &state, &interface.id, &id, &ssh)?;
    println!(
        "Prober {id}, private address {}: {}",
        primary.private_ip_address,
        data_interface_report(&ssh, &interface.mac)?
    );
    Ok(())
}

pub(super) fn terminate(aws: &Aws, files: &Files) -> Result {
    if !files.state.exists() {
        return Ok(());
    }
    let mut state = files.load()?;
    if state.probe.is_none() {
        return Ok(());
    }
    if let Some(id) = &state.probe()?.instance {
        if let Some(instance) = described_instance(aws, &state, id)? {
            if instance.state.name != "terminated" {
                aws.act(&["ec2", "terminate-instances", "--instance-ids", id.as_str()])?;
            }
            aws.act(&[
                "ec2",
                "wait",
                "instance-terminated",
                "--instance-ids",
                id.as_str(),
            ])?;
        }
        state.record_probe(files, |probe| probe.instance = None)?;
    }
    if let Some(interface) = &state.probe()?.interface {
        let described: Option<aws::NetworkInterfaces> = gone_if_missing(aws.read(&[
            "ec2",
            "describe-network-interfaces",
            "--network-interface-ids",
            interface.id.as_str(),
        ]))?;
        if let Some(described) = described {
            require_tag(
                described
                    .network_interfaces
                    .iter()
                    .map(|i| i.tags.as_slice()),
                &state,
                &interface.id,
            )?;
            aws.act(&[
                "ec2",
                "wait",
                "network-interface-available",
                "--network-interface-ids",
                interface.id.as_str(),
            ])?;
            gone_if_missing(aws.act(&[
                "ec2",
                "delete-network-interface",
                "--network-interface-id",
                interface.id.as_str(),
            ]))?;
        }
        state.record_probe(files, |probe| probe.interface = None)?;
    }
    while let Some(rule) = state.probe()?.rules.last() {
        rule.revoke(aws, &state)?;
        state.record_probe(files, |probe| {
            probe.rules.pop();
        })?;
    }
    if state.probe()?.restore_source_dest {
        let id = &state
            .data_interface
            .as_ref()
            .ok_or("missing honeypot data interface")?
            .id;
        require_interface(aws, &state, id)?;
        aws.act(&[
            "ec2",
            "modify-network-interface-attribute",
            "--network-interface-id",
            id.as_str(),
            "--source-dest-check",
            "Value=true",
        ])?;
        state.record_probe(files, |probe| probe.restore_source_dest = false)?;
    }
    if let Some(group) = &state.probe()?.group {
        let described: Option<aws::SecurityGroups> = gone_if_missing(aws.read(&[
            "ec2",
            "describe-security-groups",
            "--group-ids",
            group.as_str(),
        ]))?;
        if let Some(described) = described {
            require_tag(
                described.security_groups.iter().map(|g| g.tags.as_slice()),
                &state,
                group,
            )?;
            gone_if_missing(aws.act(&[
                "ec2",
                "delete-security-group",
                "--group-id",
                group.as_str(),
            ]))?;
        }
        state.record_probe(files, |probe| probe.group = None)?;
    }
    if let Some(key) = &state.probe()?.key {
        delete_key(aws, &state, key)?;
        state.record_probe(files, |probe| probe.key = None)?;
    }
    let known_hosts = files.known_hosts.with_file_name("probe_known_hosts");
    if known_hosts.exists() {
        std::fs::remove_file(known_hosts)?;
    }
    state.probe = None;
    files.save(&state)?;
    println!("Prober terminated; its rules removed and source/destination checking restored");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn group_permissions_keep_the_peer_and_port_scope() {
        let peer = SecurityGroupId::try_from("sg-abc123".to_owned()).unwrap();
        for port in [None, Some(22)] {
            let value = permission(&peer, port);
            let read: Permission =
                serde_json::from_slice(&serde_json::to_vec(&value).unwrap()).unwrap();
            assert_eq!(read.from_port, port);
            assert_eq!(read.to_port, port);
            assert_eq!(read.user_id_group_pairs[0].group_id, peer);
            assert_eq!(
                read.ip_protocol,
                if port.is_none() {
                    Protocol::All
                } else {
                    Protocol::Tcp
                }
            );
        }
    }

    #[test]
    fn proxy_uses_separate_keys_and_pins_both_hosts() {
        let jump = Ssh {
            key: "/home/user/a key".into(),
            known_hosts: "/home/user/hosts".into(),
            host: "198.51.100.4".parse().unwrap(),
            jump: None,
            control: None,
        };
        let probe = Ssh {
            key: "/home/user/probe".into(),
            known_hosts: jump.known_hosts.clone(),
            host: "10.0.0.3".parse().unwrap(),
            jump: Some(Box::new(jump.clone())),
            control: None,
        };
        let options = probe.options();
        let proxy = options
            .iter()
            .find_map(|o| o.strip_prefix("ProxyCommand="))
            .unwrap();
        let arguments = shlex::split(proxy).unwrap();
        assert!(
            arguments
                .windows(2)
                .any(|w| w == ["-i", jump.key.to_str().unwrap()])
        );
        assert!(
            arguments
                .windows(2)
                .any(|w| w == ["-W", &format!("{}:22", probe.host)])
        );
        assert_eq!(arguments.last(), Some(&jump.destination()));
        for args in [&arguments, &options] {
            assert!(args.iter().any(|a| a.starts_with("UserKnownHostsFile=")));
            assert!(args.iter().any(|a| a == "StrictHostKeyChecking=accept-new"));
        }
        assert!(
            options
                .windows(2)
                .any(|w| w == ["-i", probe.key.to_str().unwrap()])
        );
    }
}
