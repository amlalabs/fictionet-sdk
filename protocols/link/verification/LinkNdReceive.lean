import LinkNdDriveOptions

/-! # A received ND message, against RFC 4861

`received_model`: what a caller of `ndp::Message` gets for a whole
message (`LinkNdDrive.received`) is what `LinkNdModel.ndModel` decides:
the header event, one event for each option it delivers, then `End`, when
`ndModel` accepts, and a refusal when it refuses. With `LinkNdModel`'s
theorems about `ndModel`, this gives the parser against `LinkWireSpec`:
every outcome is one `Link.Nd.Receives` allows (`received_receives`), and
the parser refuses exactly the messages that break a rule of
`Link.Nd.Rejects`, or that are valid with an option the receiver cannot
use (`received_rejects`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning

namespace LinkNdReceive

theorem ndModel_hop (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (D : Link.Bytes)
    (h : ip.hopLimit ≠ 255) : LinkNdModel.ndModel rx ip D = none := by
  unfold LinkNdModel.ndModel
  simp [h]

theorem ndModel_fails (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (D : Link.Bytes)
    (hh : ip.hopLimit = 255) (h : ¬ ∃ k, LinkNdDriveHeader.Passes rx ip D k) :
    LinkNdModel.ndModel rx ip D = none := by
  unfold LinkNdModel.ndModel
  simp only [hh, ne_eq, not_true_eq_false, ↓reduceIte]
  rcases hk : Link.Nd.kindOf (Link.byteAt D 0) with _ | k
  · rfl
  · simp only
    by_cases hs : D.length < k.fixedLen
    · simp [hs]
    by_cases hc : Link.byteAt D 1 = 0
    swap
    · simp [hs, hc]
    by_cases ha : LinkNdHeaderFacts.allowed rx ip.src (Link.Nd.bodyOf k D) = true
    swap
    · simp [hs, hc, ha]
    by_cases hv : LinkNdAddressFacts.AddressValid (Link.Nd.bodyOf k D) ip.src ip.dst
    swap
    · simp [hs, hc, ha, hv]
    exact absurd ⟨k, hk, by omega, hc, ha, hv⟩ h

theorem ndModel_passes (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (D : Link.Bytes)
    (k : Link.Nd.Kind) (hh : ip.hopLimit = 255) (hp : LinkNdDriveHeader.Passes rx ip D k) :
    LinkNdModel.ndModel rx ip D =
      match LinkNdModel.optModel rx k ip.src (D.drop k.fixedLen) with
      | none => none
      | some os => if Link.Nd.checksumValid ip D then some (Link.Nd.bodyOf k D, os) else none := by
  obtain ⟨hk, hfull, hc, ha, hv⟩ := hp
  unfold LinkNdModel.ndModel
  have hs : ¬ D.length < k.fixedLen := by omega
  simp only [hh, ne_eq, not_true_eq_false, ↓reduceIte, hk, hs, hc, ha, hv, not_true_eq_false,
    Bool.true_eq_false]
  rcases LinkNdModel.optModel rx k ip.src (D.drop k.fixedLen) with _ | os
  · rfl
  · by_cases hcs : Link.Nd.checksumValid ip D = true <;> simp [hcs]

section

variable {R : Type} (inst : ndp.ReceiverView R)

/-- A whole message, as a caller receives it, does what `ndModel` says:
the header event, the options it delivers and `End` when `ndModel`
accepts, each option meaning what `Link.Nd.interpret` reads; a refusal
when it refuses. -/
theorem received_model (rx : Link.Nd.Receiver) (rcv : R)
    (hcalls : LinkNdHeader.ReceiverCalls inst rcv rx)
    (hmtu : ∃ m, inst.configured_mtu rcv = ok m ∧ m.map (fun x => x.val) = rx.configuredMtu)
    (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = LinkWire.ip6 env.source.val) (hdst : ip.dst = LinkWire.ip6 env.destination.val)
    (hhop : ip.hopLimit = env.hop_limit.val)
    (hsource : beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (LinkNdChecksum.destination env).val =
      ip.pseudoDestination.toList.map Link.toWire)
    (icmp : List U8) (hlen : icmp.length ≤ LinkNdRun.MAX) :
    ∃ r, LinkNdDrive.received inst env rcv icmp = ok r ∧
      match r with
      | .ok evs => ∃ (H : ndp.Header) (os : List ndp.NdOption),
          evs = .Header H :: os.map .Option ++ [.End] ∧
          LinkNdModel.ndModel rx ip (icmp.map Link.ofWire) =
            some (LinkNdValidate.bodyView H, os.map (LinkNdOptionRead.meaning icmp)) ∧
          ∀ o ∈ os, LinkNdOptionRead.UnknownSpansOk icmp o
      | .error _ => LinkNdModel.ndModel rx ip (icmp.map Link.ofWire) = none := by
  have hans : LinkNdOptionRead.Answers inst rcv rx := ⟨hcalls.role, hmtu⟩
  obtain ⟨sum0, hsum0, hrecv⟩ := LinkNdDriveHeader.receiving_spec inst env rcv
  unfold LinkNdDrive.received
  rw [hrecv, bind_ok]
  by_cases hop : env.hop_limit.val = 255
  swap
  · simp only [hop, ↓reduceIte]
    exact ⟨_, rfl, ndModel_hop rx ip _ (by rw [hhop]; exact hop)⟩
  simp only [hop, ↓reduceIte]
  have hh : ip.hopLimit = 255 := by rw [hhop, hop]
  rcases LinkNdDriveHeader.header_phase inst rx rcv hcalls env ip hsrc hdst sum0 hsum0 icmp hlen with
    ⟨hno, e, he⟩ | ⟨k, H, s1, hpass, hview, hfold1, hafter⟩
  · exact ⟨.error e, he, ndModel_fails rx ip _ hh hno⟩
  have hbetween : LinkNdDriveOptions.Between env rcv icmp H k.fixedLen s1 :=
    ⟨hafter.envelope, hafter.receiver, hafter.sending, hafter.done, hafter.out,
      hafter.header_done, hafter.have0, hafter.header, hafter.total, hafter.sum⟩
  have hfull : k.fixedLen ≤ icmp.length := by simpa using hpass.2.1
  obtain ⟨r, hr, hout⟩ := LinkNdDriveOptions.options_phase inst rx rcv hans env ip hsrc hsource
    hdestination icmp hlen H _ (icmp.drop k.fixedLen) k.fixedLen s1 [.Header H] rfl rfl hfull
    hbetween
  have hkind : LinkNdOptions.headerKind H = k := LinkNdDriveHeader.kind_of_view H k _ hview
  refine ⟨r, ?_, ?_⟩
  · rw [← List.take_append_drop k.fixedLen icmp, LinkNdDrive.fold_append, hfold1]
    exact hr
  have hmod := ndModel_passes rx ip _ k hh hpass
  rw [← List.map_drop] at hmod
  cases r with
  | ok evs =>
    obtain ⟨os, hevs, hopt, hcs, hsp⟩ := hout
    rw [hkind] at hopt
    refine ⟨H, os, by rw [hevs]; simp, ?_, hsp⟩
    rw [hmod, hopt]
    simp [hcs, hview]
  | error e =>
    rw [hmod]
    rcases hout with hopt | hcs
    · rw [hkind] at hopt
      rw [hopt]
    · rcases LinkNdModel.optModel rx k ip.src ((icmp.drop k.fixedLen).map Link.ofWire) with _ | os
      · rfl
      · simp [hcs]

/-- A valid message breaks no rule. -/
theorem valid_no_rejects (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (D : Link.Bytes)
    (m : Link.Nd.Message) (hv : Link.Nd.Valid rx ip D m) (e : Link.Nd.Error) :
    ¬ Link.Nd.Rejects rx ip D e := by
  obtain ⟨_, k, hk, hb, _, _⟩ := hv
  rintro ⟨_, k', hk', he⟩
  rw [hk] at hk'
  cases hk'
  rw [hb] at he
  cases he

theorem received_receives_spans (rx : Link.Nd.Receiver) (hwf : rx.WellFormed) (rcv : R)
    (hcalls : LinkNdHeader.ReceiverCalls inst rcv rx)
    (hmtu : ∃ m, inst.configured_mtu rcv = ok m ∧ m.map (fun x => x.val) = rx.configuredMtu)
    (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = LinkWire.ip6 env.source.val) (hdst : ip.dst = LinkWire.ip6 env.destination.val)
    (hhop : ip.hopLimit = env.hop_limit.val)
    (hsource : beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (LinkNdChecksum.destination env).val =
      ip.pseudoDestination.toList.map Link.toWire)
    (icmp : List U8) (hlen : icmp.length ≤ LinkNdRun.MAX) :
    ∃ r, LinkNdDrive.received inst env rcv icmp = ok r ∧
      match r with
      | .ok evs => ∃ (H : ndp.Header) (os : List ndp.NdOption),
          evs = .Header H :: os.map .Option ++ [.End] ∧
          Link.Nd.ReceivesConfiguredFor true rx ip (icmp.map Link.ofWire)
            (.accept (LinkNdValidate.bodyView H) (os.map (LinkNdOptionRead.meaning icmp))) ∧
          ∀ o ∈ os, LinkNdOptionRead.UnknownSpansOk icmp o
      | .error _ => Link.Nd.ReceivesConfiguredFor true rx ip (icmp.map Link.ofWire) .discard := by
  obtain ⟨r, hr, hm⟩ := received_model inst rx rcv hcalls hmtu env ip hsrc hdst hhop hsource
    hdestination icmp hlen
  refine ⟨r, hr, ?_⟩
  have hrec := LinkNdModel.model_receives rx hwf ip (icmp.map Link.ofWire)
  cases r with
  | ok evs =>
    obtain ⟨H, os, he, hn, hsp⟩ := hm
    rw [hn] at hrec
    exact ⟨H, os, he, hrec, hsp⟩
  | error e =>
    rw [hm] at hrec
    exact hrec

/-- Every outcome of a whole message, as a caller receives it, is one
`Link.Nd.Receives` allows: the header and the options it delivers, each
meaning what `Link.Nd.interpret` reads, or a discard. -/
theorem received_receives (rx : Link.Nd.Receiver) (hwf : rx.WellFormed) (rcv : R)
    (hcalls : LinkNdHeader.ReceiverCalls inst rcv rx)
    (hmtu : ∃ m, inst.configured_mtu rcv = ok m ∧ m.map (fun x => x.val) = rx.configuredMtu)
    (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = LinkWire.ip6 env.source.val) (hdst : ip.dst = LinkWire.ip6 env.destination.val)
    (hhop : ip.hopLimit = env.hop_limit.val)
    (hsource : beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (LinkNdChecksum.destination env).val =
      ip.pseudoDestination.toList.map Link.toWire)
    (icmp : List U8) (hlen : icmp.length ≤ LinkNdRun.MAX) :
    ∃ r, LinkNdDrive.received inst env rcv icmp = ok r ∧
      match r with
      | .ok evs => ∃ (H : ndp.Header) (os : List ndp.NdOption),
          evs = .Header H :: os.map .Option ++ [.End] ∧
          Link.Nd.ReceivesConfiguredFor true rx ip (icmp.map Link.ofWire)
            (.accept (LinkNdValidate.bodyView H) (os.map (LinkNdOptionRead.meaning icmp)))
      | .error _ => Link.Nd.ReceivesConfiguredFor true rx ip (icmp.map Link.ofWire) .discard := by
  obtain ⟨r, hr, hm⟩ := received_receives_spans inst rx hwf rcv hcalls hmtu env ip hsrc hdst hhop
    hsource hdestination icmp hlen
  refine ⟨r, hr, ?_⟩
  cases r with
  | ok evs => obtain ⟨H, os, he, hrec, -⟩ := hm; exact ⟨H, os, he, hrec⟩
  | error e => exact hm

/-- The parser refuses exactly the messages of an ND type that break a
rule of RFC 4861 (`Link.Nd.Rejects`), and valid ones with a used option
the receiver cannot use; it takes none that breaks a rule. A Redirect to
a router, which the router may discard privately (section 8.2), is the
one exception. -/
theorem received_rejects (rx : Link.Nd.Receiver) (hwf : rx.WellFormed) (rcv : R)
    (hcalls : LinkNdHeader.ReceiverCalls inst rcv rx)
    (hmtu : ∃ m, inst.configured_mtu rcv = ok m ∧ m.map (fun x => x.val) = rx.configuredMtu)
    (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = LinkWire.ip6 env.source.val) (hdst : ip.dst = LinkWire.ip6 env.destination.val)
    (hhop : ip.hopLimit = env.hop_limit.val)
    (hsource : beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (LinkNdChecksum.destination env).val =
      ip.pseudoDestination.toList.map Link.toWire)
    (icmp : List U8) (hlen : icmp.length ≤ LinkNdRun.MAX) :
    ∃ r, LinkNdDrive.received inst env rcv icmp = ok r ∧
      match r with
      | .ok _ => ∀ e, ¬ Link.Nd.Rejects rx ip (icmp.map Link.ofWire) e
      | .error _ => ∀ k, Link.Nd.kindOf (Link.byteAt (icmp.map Link.ofWire) 0) = some k →
          ¬ (rx.role = .router ∧ k = .redirect) →
          (∃ e, Link.Nd.Rejects rx ip (icmp.map Link.ofWire) e) ∨
            ∃ m, Link.Nd.Valid rx ip (icmp.map Link.ofWire) m ∧
              (Link.Nd.usedOptions m).any Link.Nd.unusableOnEthernet = true := by
  obtain ⟨r, hr, hm⟩ := received_model inst rx rcv hcalls hmtu env ip hsrc hdst hhop hsource
    hdestination icmp hlen
  refine ⟨r, hr, ?_⟩
  cases r with
  | ok evs =>
    obtain ⟨H, os, -, hn, -⟩ := hm
    have hrec := LinkNdModel.model_some_receives rx hwf ip _ _ _ hn
    obtain ⟨-, h⟩ := hrec
    split at h
    · rcases h with h | ⟨-, h⟩ <;> cases h
    · rcases h with ⟨-, h⟩ | ⟨m, hv, -⟩
      · cases h
      · exact valid_no_rejects rx ip _ m hv
  | error e =>
    intro k hk hnr
    exact LinkNdModel.model_none_rejects rx hwf ip _ k hk hnr hm

end

end LinkNdReceive
