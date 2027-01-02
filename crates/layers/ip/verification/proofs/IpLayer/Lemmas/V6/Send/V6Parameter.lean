import IpLayer.Lemmas.ReportFramesAtClock
import IpLayer.Top.Routed.ReportRoom
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Lemmas.V6.Send.Settled6
import IpLayer.Lemmas.V6.Send.QuietReport6
import IpLayer.Lemmas.V6.Send.V6ParameterCall
import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Top.Routed.FirstHop6
import IpLayer.Top.Routed.Paths6
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.TakenState

/-! # The Parameter Problem about an IPv6 packet (`v6.parameter`)

`v6_parameter_routed`: with any static routes, the step of the rules, the message owed and where it goes, or the reason
why none is. `v6_parameter_spec`: without static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerTop IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What `v6.parameter` leaves of `s` for the error `err` of the packet `p`, which the host `wide` accepts: the host
`h'` and the Parameter Problem `owe`, if any, beside the ring `ring` that the room check left. It goes from an address held, whatever more `wide` counts as its own. -/
structure Parameter6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (wide : HostConfig) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (problem : v6.Problem) (err : Ipv6Error)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : Option StackBoundary.Frame)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop
    extends Owing6 mem c e6 r6 { s with host := { s.host with icmp := ring } } left now h' owe where
  prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops
  run : v6.parameter mem s.host now cast p problem = ok h'
  step : TakenStep wide (hostOf c e4 e6 g4 g6) ipChoices left (.reject6 now.val (wire p.val) (cast != .Unicast) err owe)
    { left.owe left.paths owe with errors6 := left.errors6 ++ (owe.map (fun _ => now.val)).toList }
  quiet : owe = none → QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 left now.val (wire p.val) (cast != .Unicast)

/-- What `v6.parameter` leaves when the memory refused by `no` the octets of the Parameter Problem about the packet `p`. -/
structure ParameterLost6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (problem : v6.Problem) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (no : Machines.Storage.Refusal)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  run : v6.parameter mem s.host now cast p problem = ok h'
  lost : ∃ len ≤ p.length + 48, MessageLost mem cfg s.host q now now.val false len h' no ring left drops

/-- The Parameter Problem goes, or has a reason not to; or the ring of owed messages is full, or the memory refused the octets, and
nothing is owed. -/
theorem v6_parameter_routed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (problem : v6.Problem) (err : Ipv6Error)
    (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (hnow_eq : now.val = s.host.now.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    {wide : HostConfig} (haddr : Addressed6 wide (wire p.val))
    (herr : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (hcode_le : problem.code.val ≤ 3)
    (hrep_eq : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (hgrp_iff : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    ∃ h' ring left drops,
      (∃ owe, Parameter6 mem c e4 e6 r4 r6 g4 g6 wide s q now cast p problem err h' owe ring left drops) ∨
      (v6.parameter mem s.host now cast p problem = ok h' ∧ h' = { s.host with icmp := ring } ∧
        ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops ∧ ring.most.val ≤ ring.len.val ∧
        Host.place_for_answer mem s.host now = ok (false, h')) ∨
      ∃ no, ParameterLost6 mem (hostOf c e4 e6 g4 g6) s q now cast p problem h' no ring left drops := by
  let a : Ipv6Arrival := ⟨wire p.val, cast != .Unicast, false, false⟩
  have long : 40 ≤ (wire p.val).length := by rwa [wire_length]
  have hlast_le : s.host.limit.last.val ≤ now.val := hnow_eq ▸ hinv.limitLeNow
  have hmono : s.host.limit.last.val / 100 ≤ now.val / 100 := Nat.div_le_div_right hlast_le
  obtain ⟨hdst_nl, hdst_nsc0⟩ := addressed6_static_dst_props wide (wire p.val) long haddr
  have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
    intro t ht; simp only [List.mem_map] at ht; obtain ⟨x, hx, rfl⟩ := ht
    exact le_trans (hinv.limit.past_le_last x hx) hmono
  have limited : Icmp6RateLimited 9 1 (q.errors6.map (· / 100)) := hinv.limit.rate_limited
  have exception : (Icmp6Cause.headerError err).multicastException = problem.group := by
    cases group : problem.group
    · cases err with
      | optionUnrecognized pos act =>
        by_cases two : act = 2
        · rw [hgrp_iff.mpr ⟨pos, by rw [two]⟩] at group; cases group
        · simp [Icmp6Cause.multicastException, two]
      | _ => rfl
    · obtain ⟨pos, rfl⟩ := hgrp_iff.mp group; rfl
  -- No message, with its reason.
  have silent : ∀ {left drops ring}
      (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops) h' (_ : v6.parameter mem s.host now cast p problem = ok h')
      (_ : HostSameCore mem { s.host with icmp := ring } h')
      (_ : h'.limit.last.val ≤ max s.host.limit.last.val now.val) (_ : Owes mem h'.icmp left.owed)
      (_ : LimitInv h'.limit left.errors6)
      (_ : Icmp6ErrorForbidden a problem.group ∨
        ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∨ e6.held = [] ∨
        ∃ f, Reject6From wide (hostOf c e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val) (cast != .Unicast) err
            (some f) ∧ ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (Whole.key6 f.bytes) hop)
      (_ : QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 left now.val (wire p.val) (cast != .Unicast)),
      ∃ owe, Parameter6 mem c e4 e6 r4 r6 g4 g6 wide s q now cast p problem err h' owe ring left drops := by
    intro left drops ring prefix_ h' run core last owes limit why quiet
    have errors := congrArg Whole.State.errors6 prefix_.state
    change left.errors6 = q.errors6 at errors
    have paths := congrArg Whole.State.paths prefix_.state
    change left.paths = q.paths at paths
    refine ⟨none, {
      prefix_, run, core
      last := by omega
      owes := by simpa using owes
      room := .inl rfl
      limit := by simpa using limit
      sent := nofun
      quiet := fun _ => quiet
      step := ⟨?_, rfl⟩ }⟩
    simp only [errors, paths]
    rcases why with forbidden | rate | none_ | noHop
    · exact .inl ⟨haddr, none, ⟨herr, by decide, by decide, hpast_le, limited,
        .inr (.inl (by rw [exception]; exact forbidden))⟩, trivial⟩
    · exact .inl ⟨haddr, none, ⟨herr, by decide, by decide, hpast_le, limited,
        .inr (.inr (by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using rate))⟩, trivial⟩
    · exact .inr ⟨trivial, haddr, .inl (no_own_unicast6 c e4 none_ g4 g6)⟩
    · exact .inr ⟨trivial, haddr, .inr noHop⟩
  rcases v6_parameter_call mem s.host now cast p problem h40 hv6 (cast != .Unicast) false with
    ⟨carries, run⟩ | ⟨carries, inv, hinv_40, hinv_w, call⟩
  · exact ⟨_, _, _, _, .inl (silent .unneeded s.host run (hostSameCore_refl _) (le_max_left _ _) hinv.owed hinv.limit
      (.inl (.inl carries)) (.inl (.inl (.inl carries))))⟩
  have hfix := v6_fixed_header_prefix (wire p.val) (v6ErrorInspectLength (wire p.val)) (by
    rw [← List.length_take_of_le (l := wire p.val) (i := v6ErrorInspectLength (wire p.val)) (by
      unfold v6ErrorInspectLength; split_ifs <;> omega), ← hinv_w, wire_length]
    exact hinv_40)
  have hinv_v6 := hfix.version; have hinv_src := hfix.source; have hinv_dst := hfix.destination
  rw [← hinv_w] at hinv_v6 hinv_src hinv_dst
  let source : U128 := ⟨BitVec.ofNat 128 (v6Src (wire p.val))⟩
  have source_val : source.val = v6Src (wire p.val) := Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)
  obtain ⟨h', ring, left, drops, hrep_ok, ends⟩ :=
    v6_report_spec hinv (UScalar.eq_of_val_eq hnow_eq.symm) cast inv hinv_40 (hinv_v6.trans hv6) (by rw [hinv_dst]; exact hdst_nl)
      { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group, timeout := false } nofun
      (.inr (.inr ⟨problem.code, problem.pointer, hcode_le, rfl⟩))
  rw [← call] at hrep_ok
  refine ⟨h', ring, left, drops, ?_⟩
  rw [hinv_src, hinv_dst] at ends
  obtain ⟨owe, reported, hpost⟩ | ⟨-, no, lost⟩ := ends
  swap
  · refine .inr (.inr ⟨no, hrep_ok, _, ?_, lost⟩)
    have := congrArg List.length hinv_w
    rw [wire_length, List.length_take, wire_length] at this
    simp only [Slice.length]
    omega
  have prefix_ := reported.prefix_
  -- A message that goes answers the packet as the rules say.
  have allowed : v6Src (wire p.val) ≠ 0 → v6Src (wire p.val) ≠ 1 → v6IsMulticast (v6Src (wire p.val)) = false →
      ((v6IsMulticast (v6Dst (wire p.val)) = false ∧ cast = .Unicast) ∨ problem.group = true) →
      ¬ Icmp6ErrorForbidden a
        (decide (problem.code.bv.toNat = 2 ∧ optionAction (byteAt a.packet problem.pointer.bv.toNat) = 2)) := by
    intro hs_nz hs_nl hs_nm hallow
    unfold Icmp6ErrorForbidden
    rintro (hcar | hsc0 | ⟨hfl, hm_or_lg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
    · exact carries hcar
    · exact hdst_nsc0 hsc0
    · rcases hallow with ⟨hnm, huni⟩ | hgt
      · rcases hm_or_lg with hm | hlg
        · rw [hnm] at hm; cases hm
        · simp [a, huni] at hlg
      · obtain ⟨pos, rfl⟩ := hgrp_iff.mp hgt
        simp only [Ipv6Error.report, show (2 : Nat) ≥ 2 by omega, ↓reduceIte, ErrorReport.parameterProblem.injEq] at hrep_eq
        obtain ⟨hc2, hp_eq⟩ := hrep_eq
        have hact2 := ipv6HasError_optionUnrec_action _ (wire p.val) pos 2 herr
        rw [show problem.code.bv.toNat = problem.code.val from rfl,
          show problem.pointer.bv.toNat = problem.pointer.val from rfl, ← hc2, ← hp_eq] at hfl
        change decide (2 = 2 ∧ optionAction (byteAt (wire p.val) pos) = 2) = false at hfl
        rw [hact2] at hfl; simp at hfl
    · exact hs_nz hs0
    · rw [hs_nm] at hsm; cases hsm
    · simp [a] at hany
    · exact hs_nl hs1
  have herr_for : Icmp6ErrorFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) (.headerError err)
      (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) := by
    refine ⟨herr, ?_⟩; rw [hrep_eq]
    exact ⟨(wire inv.val).take 1232, by
      rw [show BitVec.ofNat 8 problem.code.val = problem.code.bv from BitVec.eq_of_toNat_eq (by simp),
        show BitVec.ofNat 32 problem.pointer.val = problem.pointer.bv from BitVec.eq_of_toNat_eq (by simp)]⟩
  have hquote : Icmp6Quote (40 - 40) ((wire p.val).take (v6ErrorInspectLength (wire p.val))) ((wire inv.val).take 1232) := by
    unfold Icmp6Quote ipv6MinMtu; rw [hinv_w]; exact ⟨by omega, rfl⟩
  have rejected : ∀ (f : StackBoundary.Frame), Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) →
      Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6)) a
        (.headerError err) f.bytes (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) →
      f.tos = trafficClass6 f.bytes → Reject6From wide (hostOf c e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val)
        (cast != .Unicast) err (some f) := fun f rate answer tos =>
    ⟨haddr, some (f.bytes, _), ⟨herr, by decide, by decide, hpast_le, limited,
      by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using rate, answer⟩, rfl, tos⟩
  have errors := congrArg Whole.State.errors6 prefix_.state
  change left.errors6 = q.errors6 at errors
  have retained := prefix_.routed_inv hinv
  cases owe with
  | none =>
    have silent := silent prefix_ h' hrep_ok reported.core reported.last (by simpa using reported.owes)
      (by simpa [errors] using reported.limit)
    have quiet := QuietError6.of_report retained now long source_val (by rw [errors]; exact hpost)
    rcases hpost with zero | one | group | ⟨group, plain⟩ | ⟨none_, _⟩ |
      ⟨src_, hsrc_v, noHop, _, hs_nz, hs_nl, hs_nm, hallow, from_, ⟨ef, hef_m, hef_e⟩, hfrom_uni⟩ |
      ⟨-, full, same, refused⟩ | rate
    · have no : ∀ g, Icmp6ErrorForbidden a g := fun _ => .inr (.inr (.inr (.inl zero)))
      exact .inl (silent (.inl (no _)) quiet)
    · have no : ∀ g, Icmp6ErrorForbidden a g := fun _ => .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, one⟩)))))
      exact .inl (silent (.inl (no _)) quiet)
    · have no : ∀ g, Icmp6ErrorForbidden a g := fun _ => .inr (.inr (.inr (.inr (.inl group))))
      exact .inl (silent (.inl (no _)) quiet)
    · have no : Icmp6ErrorForbidden a false := .inr (.inr (.inl ⟨rfl, group.imp_right fun other => by
        show (cast != .Unicast) = true; simpa using other⟩))
      exact .inl (silent (.inl (by rw [show problem.group = false from plain]; exact no)) quiet)
    · exact .inl (silent (.inr (.inr (.inl none_))) quiet)
    · obtain rfl : src_ = source := UScalar.eq_of_val_eq (by rw [hsrc_v, source_val])
      by_cases rate : Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      swap
      · exact .inl (silent (.inr (.inl rate)) quiet)
      -- The message the host would have sent.
      let pay := inv.val.take 1232
      have hpay_w : wire pay = (wire inv.val).take 1232 := by simp [pay, wire_take]
      obtain ⟨out_w, pk_w, hbuilt⟩ :=
        v6_build_icmp6_witness c.hop_limit source from_ (.V6ParameterProblem problem.code problem.pointer)
          (.parameterProblem problem.code.bv problem.pointer.bv (wire pay)) pay (by simp [pay]) ⟨hcode_le, rfl⟩
      have hlen_w := hbuilt.length_eq
      have hi_w := hbuilt.icmp_encodes
      rw [hpay_w] at hi_w
      obtain ⟨_, hf_nm, hf_nz, hf_nl⟩ := hinv.cfgOk.addrs6_ok ef hef_m
      rw [hef_e] at hf_nm hf_nz hf_nl
      have hf_nm : v6IsMulticast from_.val = false := by
        unfold v6IsMulticast; exact decide_eq_false hf_nm
      have hown_from : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast from_.bv := by
        show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 from_.val) = true
        rw [hostOf_own6]; simp only [List.any_eq_true, beq_iff_eq]; exact ⟨ef, hef_m, by rw [hef_e]⟩
      have hsrc_bv : BitVec.ofNat 128 (v6Src out_w) = from_.bv := by
        rw [hbuilt.source]; exact BitVec.eq_of_toNat_eq (by simp)
      have hdst_bv : BitVec.ofNat 128 (v6Dst out_w) = source.bv := by
        rw [hbuilt.destination]; exact BitVec.eq_of_toNat_eq (by simp)
      have hsrc_addr : Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6))
          (BitVec.ofNat 128 (v6Dst (wire p.val))) (BitVec.ofNat 128 (v6Src out_w)) := by
        rw [hsrc_bv]
        exact ⟨hf_nz, hf_nm,
          fun hu => BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ofNat, show v6Dst (wire p.val) % 2 ^ 128 = _ from Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 24 16)]
            exact hfrom_uni hu),
          fun _ => ⟨hown_from, by simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf]⟩⟩
      have hmay_w : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk_w.header := by
        unfold Ipv6NodeMaySend; dsimp only; rw [hbuilt.pk_source, hbuilt.pk_destination, show source.bv.toNat = _ from source_val]
        exact ⟨.inl hown_from, hf_nm, hs_nz, by simp [hs_nm], fun _ => ⟨hf_nl, hs_nl, by simp [hs_nm]⟩⟩
      let f_w : StackBoundary.Frame := ⟨[], out_w, 0⟩
      have answer := rejected f_w rate ⟨long, hv6, allowed hs_nz hs_nl hs_nm hallow, nofun, herr_for,
        ⟨pk_w, 40, hbuilt.encodes _, hmay_w, hbuilt.pk_tail, by rw [hsrc_bv, hdst_bv]; exact hi_w, hquote⟩,
        by rw [hbuilt.destination, source_val], hsrc_addr⟩ hbuilt.traffic_class.symm
      refine .inl (silent (.inr (.inr (.inr ⟨f_w, answer, ?_⟩))) quiet)
      have key : Whole.key6 out_w = ⟨true, natBytes 16 from_.val, natBytes 16 source.val, 0⟩ := by
        unfold Whole.key6
        rw [source6_eq out_w (by omega), destination6_eq out_w (by omega), hbuilt.source, hbuilt.destination,
          hbuilt.traffic_class]
      have noDefault : hop6Of c.gateway6 e6 source = none := by
        rwa [router6, unselected6 noHop, Option.getD_none] at noHop
      have first := hinv.paths.firstHop6 e4 e6 g4 g6 (natBytes 16 from_.val) source 0
      rw [noDefault] at first
      show ¬ ∃ hop, FirstHop _ _ (Whole.key6 out_w) hop
      rw [key]
      exact first
    · exact .inr (.inl ⟨hrep_ok, same, prefix_, full, refused⟩)
    · exact .inl (silent (.inr (.inl rate)) quiet)
  | some f =>
    obtain ⟨hs_nz, hs_nl, hs_nm, hallow, rate, hflen, hfits, ⟨src_, hsrc_v, goes⟩, hsrc_a,
      pk, x, hx_eq, henc, hmay, -, htail, hi_enc⟩ := hpost
    obtain rfl : src_ = source := UScalar.eq_of_val_eq (by rw [hsrc_v, source_val])
    dsimp only at hx_eq hallow
    subst hx_eq
    have answer := rejected f rate ⟨long, hv6, allowed hs_nz hs_nl hs_nm hallow, nofun, herr_for,
      ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail, hi_enc, hquote⟩, goes.destination.trans hsrc_v, hsrc_a⟩
      (by rw [goes.tos, goes.traffic_class])
    exact .inl ⟨some f, {
      prefix_, run := hrep_ok, step := ⟨.inl (by rw [errors]; exact answer), rfl⟩
      core := reported.core, last := reported.last.trans (max_le hlast_le le_rfl), owes := reported.owes
      room := reported.roomy hinv, limit := by rw [errors]; exact reported.limit, quiet := nofun
      sent := fun g same => by cases same; exact ⟨hflen, hfits, _, goes⟩ }⟩

/-- Without static routes the state after the call is again one between two calls. -/
theorem v6_parameter_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) (err : Ipv6Error)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hnow_eq : now.val = s.host.now.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (herr : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (hcode_le : problem.code.val ≤ 3)
    (hrep_eq : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (hgrp_iff : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    ∃ h',
      v6.parameter mem s.host now cast p problem = ok h' ∧
      ((HostSameCore mem s.host h' ∧ ∃ (owe : Option StackBoundary.Frame) (left q' : Whole.State) (drops : List StackBoundary.Frame),
          RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left.owed False ∧
          left = { q with owed := left.owed } ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices left (.reject6 now.val (wire p.val) (cast != .Unicast) err owe) q' ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q') ∨
        (∃ ring left drops, h' = { s.host with icmp := ring } ∧
          RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left.owed True ∧
          left = { q with owed := left.owed } ∧ ring.most.val ≤ ring.len.val ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } left) ∨
        ∃ no ring left drops, ParameterLost6 mem (hostOf c e4 e6 g4 g6) s q now cast p problem h' no ring left drops) := by
  have clock : now = s.host.now := UScalar.eq_of_val_eq hnow_eq
  rcases v6_parameter_routed mem c e4 e6 [] [] g4 g6 s q now cast p problem err (.of_ipInv hinv)
      hnow_eq h40 hv6 haddr herr hcode_le hrep_eq hgrp_iff with ⟨h', ring, left, drops, ⟨owe, made⟩ | ⟨run, rfl, prefix_, full, refused⟩ | ⟨no, lost⟩⟩
  · have prefix_ := made.prefix_
    exact ⟨h', made.run, .inl ⟨{ made.core with sameQueue := prefix_.sameQueue.trans made.core.sameQueue }, owe, left, _, drops,
      prefix_.room_made (.of_ipInv hinv) clock, prefix_.state, (takenStep_self (by nofun)).mp made.step,
      made.toOwing6.ipInv (prefix_.ip_inv hinv) hnow_eq⟩⟩
  · exact ⟨_, run, .inr (.inl
      ⟨ring, left, drops, rfl, (prefix_.room_left (.of_ipInv hinv) clock refused).frame fun _ => rfl, prefix_.state, full, prefix_.ip_inv hinv⟩)⟩
  · exact ⟨h', lost.run, .inr (.inr ⟨no, ring, left, drops, lost⟩)⟩

end IpLayerV6
