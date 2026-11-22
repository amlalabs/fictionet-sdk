import RfcAcceptance
import LinkNdHostRfc

/-! # RFC acceptance: the link layer's Neighbor Discovery

The top theorems of `LinkNdHostRfc`, each checked against `rfc/link`'s
`LinkNdHost` (RFC 4861, RFC 4862). Each mutant gives an answer the spec
rules out on one input: a solicitation or advertisement that teaches
nothing, an advertisement that leaves an INCOMPLETE entry as it was, a
first packet that starts no resolution, an answer to the unspecified
source sent back to it, a test that never ends or never finds a
duplicate. See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_link

namespace LinkNdAcceptance

/-- The link-layer address 02-00-00-00-00-02. -/
def peer : Array U8 6#usize := Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8]

/-- An INCOMPLETE entry of a host. -/
def waiting : nd.Entry := ⟨.Incomplete, Array.repeat 6#usize 0#u8, .No⟩

#rfc_acceptance LinkNdHostRfc.ns_learn_rfc
  (witness := ⟨2#u128, some peer, none, trivial⟩)
  (mutant nd.ns_learn := fun _ _ e => ok e)
  (refutes := fun claim => by
    have h := claim 2#u128 (some peer) none
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 11909463468176281343)

#rfc_acceptance LinkNdHostRfc.ra_learn_rfc
  (witness := ⟨some peer, none, trivial⟩)
  (mutant nd.ra_learn := fun _ e => ok e)
  (refutes := fun claim => by
    have h := claim (some peer) none
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 15009582707071196710)

#rfc_acceptance LinkNdHostRfc.na_update_rfc
  (witness := ⟨false, true, false, some peer, some waiting, trivial⟩)
  (mutant nd.na_update := fun _ _ _ _ e => ok (e, nd.NO_ACTIONS))
  (refutes := fun claim => by
    have h := claim false true false (some peer) (some waiting)
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 5927548001368454711)

#rfc_acceptance LinkNdHostRfc.nud_step_rfc
  (witness := ⟨none, .Send .No, trivial⟩)
  (mutant nd.nud_step := fun e _ => ok (e, nd.NO_ACTIONS))
  (refutes := fun claim => by
    have h := claim none (.Send .No)
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 5580352784712405890)

#rfc_acceptance LinkNdHostRfc.na_reply_rfc
  (witness := ⟨false, peer, 0#u128, 2#u128, 1#u128, false, false, true, trivial⟩)
  (mutant nd.na_reply := fun router link source _ target _ _ _ =>
    ok ⟨source, router, true, true, target, some link⟩)
  (refutes := fun claim => by
    have h := claim false peer 0#u128 2#u128 1#u128 false false true
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 14204479530044823870)

#rfc_acceptance LinkNdHostRfc.needs_dad_rfc
  (witness := ⟨1#u8, false, trivial⟩)
  (mutant nd.needs_dad := fun _ _ => ok true)
  (refutes := fun claim => by
    have h := claim 0#u8 false
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 14546733807683963073)

#rfc_acceptance LinkNdHostRfc.dad_on_ns_rfc
  (witness := ⟨.No, 0#u128, ⟨0#u32, 0#u32⟩, by decide, trivial⟩)
  (mutant nd.dad_on_ns := fun _ _ d => ok (d, nd.Verdict.Pending))
  (refutes := fun claim => by
    have h := claim .No 0#u128 ⟨0#u32, 0#u32⟩ (by decide)
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 1121352029823832400)

#rfc_acceptance LinkNdHostRfc.dad_done_rfc
  (witness := ⟨1#u32, 1000#u64, 0#u64, 1000#u64, ⟨1#u32, 0#u32⟩, trivial⟩)
  (mutant nd.dad_done := fun _ _ _ _ _ => ok nd.Verdict.Pending)
  (refutes := fun claim => by
    have h := claim 1#u32 1000#u64 0#u64 1000#u64 ⟨1#u32, 0#u32⟩
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 12067621533395454234)

#rfc_coverage (spec := LinkNdHost)
  Link.Nd.Host.nsLearn => LinkNdHostRfc.ns_learn_rfc
  Link.Nd.Host.raLearn => LinkNdHostRfc.ra_learn_rfc
  Link.Nd.Host.naUpdate => LinkNdHostRfc.na_update_rfc
  Link.Nd.Host.nudStep => LinkNdHostRfc.nud_step_rfc
  Link.Nd.Host.naReply => LinkNdHostRfc.na_reply_rfc
  Link.Nd.Host.NeedsDad => LinkNdHostRfc.needs_dad_rfc
  Link.Nd.Host.dadOnNs => LinkNdHostRfc.dad_on_ns_rfc
  Link.Nd.Host.dadDone => LinkNdHostRfc.dad_done_rfc
  Link.Nd.Host.Answers => not covered
  Link.Nd.Host.NsSpacing => not covered
  Link.Nd.Host.QueueCapacity => not covered
  Link.Nd.Host.solicitationSource => not covered
  Link.Nd.Host.RsTimes => not covered
  Link.Nd.Host.DadTimes => not covered
  Link.Nd.Host.Memberships => not covered
  Link.Nd.Host.raVariables => not covered
  Link.Nd.Host.routerUpdate => not covered
  Link.Nd.Host.RouterRetention => not covered
  Link.Nd.Host.SelectsRouter => not covered
  Link.Nd.Host.redirectLearn => not covered
  Link.Nd.Host.slaac => not covered
  Link.Arp.RequestSpacing => not covered
  Link.Arp.FlushOk => not covered

end LinkNdAcceptance
