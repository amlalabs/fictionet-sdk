import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.SpecFields.ProtoReply
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Top.Inside.Answer4
import IpLayer.Top.Inside.Held4

/-! # The rules for an IPv4 datagram that arrives inside the host

What a configured host that holds the destination may do with the datagram, the host may do with it inside. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {cfg : HostConfig} {q : Whole.State} {t : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}

/-- A datagram for a transport. -/
theorem recv4_inside {out : Host.Upward}
    (step : Whole.Step { cfg with loopback := true, rejectOwnSource4 := false } ipChoices q (.recv4 p link out) q) :
    Whole.Step (insideHost cfg) ipChoices q (.recv4 p link out) q := step

/-- A whole datagram to an address of the host that the host does not accept, for its source, is dropped. -/
theorem recv4_unaddressed {destination : U32} (well : WellFormed4 p) (clean : Clean4 p) (whole : Whole4 p)
    (allowed : SourceRouteAllowed4 ipChoices p) (to_ : destination4 p = natBytes 4 destination.val)
    (own : cfg.local4 (natBytes 4 destination.val) = true) (foreign : ¬ Addressed4 cfg p link) :
    Whole.Step cfg ipChoices q (.recv4 p link .none) q := by
  refine ⟨.inl ⟨allowed, ⟨(foreign ·.1.2.2.1), fun ⟨⟨_, _, d, means, takes⟩, _⟩ => ?_⟩, (foreign ·.2.2.2.1),
    (absurd whole ·.2.2.2)⟩, rfl⟩
  obtain ⟨d', _, read⟩ := meaning4_fields p well clean.1
  cases (means.symm.trans read.meaning : some d = some d')
  have takes := takes.fields
  refine takes.not_for_host ⟨fun is => takes.dst_not_loopback is.2, .inl ?_⟩
  show cfg.local4 (natBytes 4 d.header.dst.toNat) = true
  rw [read.dst_eq, to_, addr4_natBytes]
  exact own

/-- An ICMP message that is neither a Redirect nor an Echo Request. -/
theorem icmp4_inside {out : Host.Upward} {act : Icmp4Action}
    (quiet : ∀ d x, ipv4Meaning p false ipChoices.timestampOption = some d → icmp4Meaning d.payload = some x →
      (∀ code id sq data, x ≠ .echo code id sq data) ∧ ∀ code g r, x ≠ .redirect code g r)
    (step : Whole.Step { cfg with loopback := true, rejectOwnSource4 := false } ipChoices q (.icmp4 t p link out act []) q) :
    ∃ act', Whole.Step (insideHost cfg) ipChoices q (.icmp4 t p link out act' []) q := by
  obtain ⟨paths, owed, is⟩ := step_icmp4_facts step
  have kept : paths = q.paths := (congrArg Whole.State.paths is.state_eq).symm
  have same : owed = q.owed := by simpa using (congrArg Whole.State.owed is.state_eq).symm
  subst kept same
  obtain ⟨act', answer⟩ := answer4_inside (cfg := { cfg with rejectOwnSource4 := false }) rfl quiet
    (answer4_loopback (on := true).mp is.answer)
  exact ⟨act', StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
    icmp_protocol := is.icmp_protocol, accepted := is.accepted, recv_icmp := is.recv_icmp, answer := answer
    rerouted := rerouted_refl _ _ _, state_eq := is.state_eq }⟩

end IpLayerTop
