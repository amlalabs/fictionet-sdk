//! `expose` and `unexpose`: the honeypot on its own public address.
//!
//! `expose` allocates the honeypot's Elastic IP, maps it to the data
//! interface, restarts the service with that public address, and opens the
//! data security group to all traffic in both directions. With both
//! directions open, AWS leaves TCP and UDP flows untracked, so a scan does not
//! use up the instance's connection-tracking allowance. `unexpose` closes the
//! group, unmaps the address, restarts the service without it and releases
//! it. Both record each step as it happens, so either can be run again after
//! an interruption.

use super::*;
use aws::AssociationId;
use prober::{Direction, Protocol, Rule};

/// What `expose` created, recorded as it goes.
#[derive(Default, Serialize, Deserialize)]
pub(super) struct Exposure {
    address: Option<ElasticIp>,
    association: Option<AssociationId>,
    rules: Vec<Rule>,
}

impl State {
    fn exposure(&self) -> Result<&Exposure> {
        self.exposure
            .as_ref()
            .ok_or_else(|| "no exposure recorded".into())
    }

    fn record_exposure(&mut self, files: &Files, change: impl FnOnce(&mut Exposure)) -> Result {
        let exposure = self.exposure.as_mut().ok_or("no exposure recorded")?;
        change(exposure);
        files.save(self)
    }
}

const RULE_DESCRIPTION: &str = "Fictionet honeypot: all traffic";

/// One `--ip-permissions` entry that admits every protocol and port.
#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "PascalCase")]
struct OpenPermission {
    ip_protocol: Protocol,
    ip_ranges: Vec<IpRange>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    ipv6_ranges: Vec<Ipv6Range>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "PascalCase")]
struct IpRange {
    cidr_ip: String,
    description: String,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "PascalCase")]
struct Ipv6Range {
    cidr_ipv6: String,
    description: String,
}

/// The whole internet: IPv4 and IPv6 inbound, IPv4 outbound. The data
/// interface has no IPv6 address, so outbound IPv6 would carry nothing.
fn open_permission(direction: Direction) -> OpenPermission {
    OpenPermission {
        ip_protocol: Protocol::All,
        ip_ranges: vec![IpRange {
            cidr_ip: "0.0.0.0/0".into(),
            description: RULE_DESCRIPTION.into(),
        }],
        ipv6_ranges: match direction {
            Direction::Ingress => vec![Ipv6Range {
                cidr_ipv6: "::/0".into(),
                description: RULE_DESCRIPTION.into(),
            }],
            Direction::Egress => Vec::new(),
        },
    }
}

/// The AWS CLI arguments that open `group` in `direction`, with the rules
/// tagged as this launch's.
fn open_arguments(state: &State, group: &SecurityGroupId, direction: Direction) -> Vec<String> {
    vec![
        "ec2".into(),
        direction.authorize().into(),
        "--group-id".into(),
        group.to_string(),
        "--ip-permissions".into(),
        serde_json::to_string(&[open_permission(direction)]).expect("permission serializes"),
        "--tag-specifications".into(),
        tag_specification("security-group-rule", &state.name("public"), &state.launch),
    ]
}

/// The Elastic IP as AWS describes it now, after checking its tag. `None`
/// once AWS no longer knows it.
fn described_address(
    aws: &Aws,
    state: &State,
    allocation: &AllocationId,
) -> Result<Option<aws::Address>> {
    let described: Option<aws::Addresses> = gone_if_missing(aws.read(&[
        "ec2",
        "describe-addresses",
        "--allocation-ids",
        allocation.as_str(),
    ]))?;
    let Some(described) = described else {
        return Ok(None);
    };
    require_tag(
        described.addresses.iter().map(|a| a.tags.as_slice()),
        state,
        allocation,
    )?;
    Ok(described.addresses.into_iter().next())
}

/// Rewrites the unit for the addresses the data interface has now and
/// restarts the service.
fn restart(aws: &Aws, files: &Files, state: &State) -> Result {
    let ssh = state.ssh(files)?;
    let service = state.service(aws, &ssh)?;
    restart_service(&ssh, &service)?;
    println!("Service restarted: {}", service.command().join(" "));
    Ok(())
}

pub(super) fn expose(aws: &Aws, files: &Files) -> Result {
    let mut state = files.load()?;
    if state.probe.is_some() {
        return Err("a private prober is recorded; run honeypot-aws probe terminate first".into());
    }
    let instance = described(aws, &state)?.ok_or("the recorded instance no longer exists")?;
    if instance.state.name != "running" {
        return Err(format!(
            "{} is {}; start it first",
            instance.instance_id, instance.state.name
        )
        .into());
    }
    let group = state
        .data_group
        .clone()
        .ok_or("launch created no data security group")?;
    let data = state
        .data_interface
        .as_ref()
        .ok_or("launch created no data interface")?
        .id
        .clone();
    require_interface(aws, &state, &data)?;
    if state.exposure.is_none() {
        state.exposure = Some(Exposure::default());
        files.save(&state)?;
    }

    if state.exposure()?.address.is_none() {
        let allocated: aws::AllocatedAddress = aws.read(&[
            "ec2",
            "allocate-address",
            "--domain",
            "vpc",
            "--tag-specifications",
            &tag_specification("elastic-ip", &state.name("data"), &state.launch),
        ])?;
        state.record_exposure(files, |exposure| {
            exposure.address = Some(ElasticIp {
                allocation: allocated.allocation_id,
                public_ip: allocated.public_ip,
            })
        })?;
    }
    let address = state.exposure()?.address.as_ref().expect("recorded above");
    let (allocation, public_ip) = (address.allocation.clone(), address.public_ip);
    if state.exposure()?.association.is_none() {
        described_address(aws, &state, &allocation)?.ok_or("the recorded Elastic IP is gone")?;
        let associated: aws::AssociatedAddress = aws.read(&[
            "ec2",
            "associate-address",
            "--allocation-id",
            allocation.as_str(),
            "--network-interface-id",
            data.as_str(),
        ])?;
        state.record_exposure(files, |exposure| {
            exposure.association = Some(associated.association_id)
        })?;
    }
    println!("Elastic IP {public_ip} on the data interface {data}");

    restart(aws, files, &state)?;

    if state.exposure()?.rules.is_empty() {
        let described: aws::SecurityGroups = aws.read(&[
            "ec2",
            "describe-security-groups",
            "--group-ids",
            group.as_str(),
        ])?;
        if described
            .security_groups
            .iter()
            .any(|g| !g.ip_permissions.is_empty() || !g.ip_permissions_egress.is_empty())
        {
            return Err(
                format!("the data security group {group} has rules expose did not make").into(),
            );
        }
    }
    for direction in [Direction::Ingress, Direction::Egress] {
        if state
            .exposure()?
            .rules
            .iter()
            .any(|r| r.direction == direction)
        {
            continue;
        }
        require_group(aws, &state, &group)?;
        let arguments = open_arguments(&state, &group, direction);
        let created: aws::SecurityGroupRules =
            aws.read(&arguments.iter().map(String::as_str).collect::<Vec<_>>())?;
        state.record_exposure(files, |exposure| {
            exposure
                .rules
                .extend(created.security_group_rules.into_iter().map(|rule| Rule {
                    id: rule.security_group_rule_id,
                    group: group.clone(),
                    direction,
                }))
        })?;
    }
    println!(
        "Data security group {group}: all traffic in from 0.0.0.0/0 and ::/0, out to 0.0.0.0/0"
    );
    println!("The honeypot is public at {public_ip}");
    Ok(())
}

pub(super) fn unexpose(aws: &Aws, files: &Files) -> Result {
    let mut state = files.load()?;
    if state.exposure.is_none() {
        println!("Not exposed");
        return Ok(());
    }
    while let Some(rule) = state.exposure()?.rules.last() {
        rule.revoke(aws, &state)?;
        println!("Rule {} revoked", rule.id);
        state.record_exposure(files, |exposure| {
            exposure.rules.pop();
        })?;
    }
    unmap(aws, files, &mut state)?;

    if described(aws, &state)?.is_some_and(|i| i.state.name == "running") {
        restart(aws, files, &state)?;
    }

    if let Some(address) = &state.exposure()?.address {
        release_address(aws, &state, address)?;
    }
    state.exposure = None;
    files.save(&state)?;
    println!("The honeypot is private again");
    Ok(())
}

/// Takes the honeypot Elastic IP off the data interface, if `expose` put it
/// there and it is still there. The data interface outlives the instance,
/// so the mapping does too.
pub(super) fn unmap(aws: &Aws, files: &Files, state: &mut State) -> Result {
    let Some(exposure) = &state.exposure else {
        return Ok(());
    };
    if let (Some(association), Some(address)) = (&exposure.association, &exposure.address) {
        if let Some(described) = described_address(aws, state, &address.allocation)?
            && described.association_id.as_ref() == Some(association)
        {
            gone_if_missing(aws.act(&[
                "ec2",
                "disassociate-address",
                "--association-id",
                association.as_str(),
            ]))?;
        }
        println!("Elastic IP {} unmapped", address.public_ip);
    }
    state.record_exposure(files, |exposure| exposure.association = None)
}

/// The honeypot Elastic IP, if `expose` allocated one.
pub(super) fn address(state: &State) -> Option<&ElasticIp> {
    state.exposure.as_ref().and_then(|e| e.address.as_ref())
}

/// Releases a recorded Elastic IP after checking its tag; one AWS no longer
/// knows is already gone.
pub(super) fn release_address(aws: &Aws, state: &State, address: &ElasticIp) -> Result {
    if described_address(aws, state, &address.allocation)?.is_some() {
        gone_if_missing(aws.act(&[
            "ec2",
            "release-address",
            "--allocation-id",
            address.allocation.as_str(),
        ]))?;
    }
    println!("Elastic IP {} released", address.public_ip);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn state() -> State {
        serde_json::from_value(serde_json::json!({
            "launch": "1794476134",
            "subnet": "subnet-0abc",
            "vpc": "vpc-0abc",
            "cidr": "172.31.16.0/20",
            "key": null,
            "management_group": "sg-0aaa",
            "data_group": "sg-0bbb",
            "data_interface": null,
            "instance": "i-0abc",
            "management_address": null,
            "data_attached": true,
            "deployed_commit": null,
            "probe": null,
        }))
        .unwrap()
    }

    fn permission(arguments: &[String]) -> OpenPermission {
        let at = arguments
            .iter()
            .position(|a| a == "--ip-permissions")
            .unwrap();
        let mut permissions: Vec<OpenPermission> =
            serde_json::from_str(&arguments[at + 1]).unwrap();
        assert_eq!(permissions.len(), 1);
        permissions.remove(0)
    }

    #[test]
    fn ingress_admits_every_protocol_from_both_internets() {
        let state = state();
        let group = state.data_group.clone().unwrap();
        let arguments = open_arguments(&state, &group, Direction::Ingress);
        assert_eq!(arguments[1], "authorize-security-group-ingress");
        assert!(
            arguments
                .windows(2)
                .any(|w| w == ["--group-id", group.as_str()])
        );
        let open = permission(&arguments);
        assert_eq!(open.ip_protocol, Protocol::All);
        let v4: Vec<_> = open.ip_ranges.iter().map(|r| r.cidr_ip.as_str()).collect();
        let v6: Vec<_> = open
            .ipv6_ranges
            .iter()
            .map(|r| r.cidr_ipv6.as_str())
            .collect();
        assert_eq!(v4, ["0.0.0.0/0"]);
        assert_eq!(v6, ["::/0"]);
    }

    #[test]
    fn egress_sends_every_protocol_to_the_ipv4_internet() {
        let state = state();
        let group = state.data_group.clone().unwrap();
        let arguments = open_arguments(&state, &group, Direction::Egress);
        assert_eq!(arguments[1], "authorize-security-group-egress");
        let open = permission(&arguments);
        assert_eq!(open.ip_protocol, Protocol::All);
        let v4: Vec<_> = open.ip_ranges.iter().map(|r| r.cidr_ip.as_str()).collect();
        assert_eq!(v4, ["0.0.0.0/0"]);
        assert!(open.ipv6_ranges.is_empty());
    }

    #[test]
    fn opened_rules_carry_this_launchs_tag() {
        let state = state();
        let group = state.data_group.clone().unwrap();
        for direction in [Direction::Ingress, Direction::Egress] {
            let arguments = open_arguments(&state, &group, direction);
            let at = arguments
                .iter()
                .position(|a| a == "--tag-specifications")
                .unwrap();
            let spec: serde_json::Value = serde_json::from_str(&arguments[at + 1]).unwrap();
            assert_eq!(spec[0]["ResourceType"], "security-group-rule");
            let tags: Vec<aws::Tag> = serde_json::from_value(spec[0]["Tags"].clone()).unwrap();
            assert!(carries(&tags, &state.launch));
            assert!(!carries(&tags, "another launch"));
        }
    }

    #[test]
    fn a_state_from_before_exposure_loads_as_private() {
        assert!(state().exposure.is_none());
    }

    #[test]
    fn a_recorded_exposure_survives_the_state_file() {
        let mut state = state();
        let group = state.data_group.clone().unwrap();
        state.exposure = Some(Exposure {
            address: Some(ElasticIp {
                allocation: AllocationId::try_from("eipalloc-0abc".to_owned()).unwrap(),
                public_ip: Ipv4Addr::new(198, 51, 100, 20),
            }),
            association: Some(AssociationId::try_from("eipassoc-0abc".to_owned()).unwrap()),
            rules: vec![Rule {
                id: aws::SecurityGroupRuleId::try_from("sgr-0abc".to_owned()).unwrap(),
                group: group.clone(),
                direction: Direction::Egress,
            }],
        });
        let read: State = serde_json::from_slice(&serde_json::to_vec(&state).unwrap()).unwrap();
        assert_eq!(
            address(&read).map(|a| a.public_ip),
            Some(Ipv4Addr::new(198, 51, 100, 20))
        );
        let exposure = read.exposure.unwrap();
        assert_eq!(
            exposure.association,
            state.exposure.as_ref().unwrap().association
        );
        let [rule] = exposure.rules.as_slice() else {
            panic!("one rule recorded");
        };
        assert_eq!(rule.group, group);
        assert_eq!(rule.direction, Direction::Egress);
    }
}
