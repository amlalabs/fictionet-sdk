# Observed deviations

Real SSH traffic, checked against the SSH protocol spec, shows public servers
departing from an RFC 4253 requirement. Each entry below states what a real
peer does next to the RFC rule it breaks. The protocol spec keeps the RFC
rule as written, and the engine core stays strict. `SshObserved.lean` names
each departure as an `Ssh.Observed.Relaxation` and states the identification
rules with exactly that clause weakened; the protocol spec, the engine spec
and the engine never import it. A client lane that must reach these servers
composes it.

The traces are in `specs/tracecheck/SshTrace/Real/<Peer>.lean`: key
exchanges recorded by `specs/tracecheck/tools/ssh_capture.py` with an
OpenSSH 10.2p1 client, cut after both NEWKEYS. Every rejected trace carries
three kernel-checked theorems: `_rejected` (the RFC relation `TraceConforms`
refuses it), `_observed` (`TraceObserved` accepts it with the relaxations
named for it in `specs/tracecheck/tools/ssh_verdicts.txt`) and `_least`
(every list of relaxations that accepts it holds all of those).

## softwareVersionMinus: '-' in softwareversion

- Implementations: the public SSH front ends of Bitbucket (bitbucket.org),
  GitLab.com (gitlab.com), Gitee (gitee.com) and Hugging Face (hf.co), as
  served in November 2026. Their identification lines:
  `SSH-2.0-conker_39085fb96-1742 43c359f14bd13` (Bitbucket),
  `SSH-2.0-GitLab-SSHD` (GitLab), `SSH-2.0-ssh-pilot-1.8.10` (Gitee),
  `SSH-2.0-Huggingface-SSHD` (Hugging Face).
- Behavior: 'softwareversion' holds the minus sign. Everything else in the
  exchange conforms.
- RFC: RFC 4253 section 4.2: "Both the 'protoversion' and 'softwareversion'
  strings MUST consist of printable US-ASCII characters, with the exception
  of whitespace characters and the minus sign (-)."
- Relaxation: 'softwareversion' may hold the minus sign. 'protoversion'
  stays as the RFC writes it, and a space still ends 'softwareversion'.
- Traces: Bitbucket `clientDefault`, `curve25519`, `dh14Sha1`, `dh14Sha256`,
  `ecdhP256`; Gitlab `clientDefault`, `curve25519`, `dh14Sha1`,
  `dh14Sha256`, `ecdhP256`; Gitee `clientDefault`, `curve25519`, `dh14Sha1`,
  `dh14Sha256`, `ecdhP256`; Huggingface `clientDefault`, `curve25519`,
  `dh14Sha256`, `ecdhP256`.
