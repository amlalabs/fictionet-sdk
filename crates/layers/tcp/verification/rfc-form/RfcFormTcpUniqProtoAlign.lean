import RfcFormTcpUniqStartPrefix

/-! # Protocol boundary alignment across `RecReads` -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-- Inductive alignment of two `RecReads` incarnation lists over `tl₁` and `tl₁ ++ tl₂`. -/
theorem recReads_proto_align_aux {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)}
    {h₁ h₂ : Inc Message → Bool} :
    ∀ (b₁? b₂? : Option (Inc Message)) (xs₁ xs₂ : List (Inc Message)) (rem₂ : List Event),
      (∀ b₁ b₂, b₁? = some b₁ → b₂? = some b₂ →
        (b₁.start = .reopened ↔ b₂.start = .reopened) ∧
        b₁.start.isReopened = b₂.start.isReopened ∧
        ProtoRel b₁.proto b₂.proto ∧
        (∀ c₁ r₁, xs₁ = c₁ :: r₁ → c₁.start = .reopened →
          (∃ x₁ m₁, b₁.log.getLast? = some (.entry (.received x₁ m₁))) ∧
          (∃ x₂ m₂, b₂.log.getLast? = some (.entry (.received x₂ m₂))) ∧
          ended b₁.proto.dropLast = false)) →
      (b₁?.isSome ↔ b₂?.isSome) →
      Linked (b₁?.map Inc.toConn) (xs₁.map Inc.toConn) →
      Linked (b₂?.map Inc.toConn) (xs₂.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm xs₁ →
      IncReopens cfgOf secret tolPpm xs₂ →
      (∀ c, xs₂.getLast? = some c → ended c.proto = true →
        nextStart c.toConn = .fresh ∨ nextStart c.toConn = .listen) →
      (∀ c ∈ xs₁, c.Ok cfgOf secret tolPpm cfg (s₁ c) (h₁ c)) →
      (∀ c ∈ xs₂, c.Ok cfgOf secret tolPpm cfg (s₂ c) (h₂ c)) →
      AllReopenClean xs₁ →
      AllListenStartClean xs₁ →
      (xs₁.map pevs).flatten ++ rem₂ = (xs₂.map pevs).flatten →
      (∀ c₁ r₁, xs₁ = c₁ :: r₁ →
        (∃ c₂ r₂, xs₂ = c₂ :: r₂ ∧
          StartRel c₁.start c₂.start ∧
          ProtoRel (proj (entries c₁.carried)) (proj (entries c₂.carried)) ∧
          (ended (proj (entries c₁.carried)) = false)) ∨
        (xs₂ = [] ∧ r₁ = [] ∧ c₁.proto = [])) →
      ∀ k c₁, xs₁[k]? = some c₁ →
        c₁.proto = [] ∨
        ∃ c₂ rest₂, xs₂.drop k = c₂ :: rest₂ ∧ StartRel c₁.start c₂.start ∧
          (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto ∧ pevs c₂ = pevs c₁) ∧
          (ended c₁.proto = false →
            ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p ∧
              pevs c₂ = pevs c₁ ++ ext_p ∧ (xs₁.getLast? = some c₁ →
                (∀ e ∈ ext_p, e ∈ rem₂) ∧
                ((∀ e ∈ rem₂, match e with | .received _ => False | _ => True) →
                  ¬ Superseded (rest₂.map Inc.toConn)))) := by
  intro b₁? b₂? xs₁
  induction xs₁ generalizing b₁? b₂? with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k c hc; cases hc
  | cons c₁ r₁ ih =>
    intro xs₂ rem₂ hb hbi hL1 hL2 hRe1 hRe2 hLast2 hOk1 hOk2 hCl1 hLs1 hflat hhead
    rcases hhead c₁ r₁ rfl with ⟨c₂, r₂, rfl, hsrel, hcar, hcar_ne⟩ | ⟨rfl, rfl, hemp⟩
    · -- Both `xs₁ = c₁ :: r₁` and `xs₂ = c₂ :: r₂` are non-empty.
      have hst := hsrel.reopened_iff
      have hst_reop := hsrel.isReopened_eq
      obtain ⟨net₁, hnet₁, -, htr1⟩ := hOk1 c₁ List.mem_cons_self
      obtain ⟨net₂, hnet₂, -, htr2⟩ := hOk2 c₂ List.mem_cons_self
      have hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm c₁.agreed c₁.proto := htr1.2.2.2.2.1
      have hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm c₂.agreed c₂.proto := htr2.2.2.2.2.1
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hflat
      -- Either `pevs c₁` is a prefix of `pevs c₂` or `pevs c₂` is a strict prefix of `pevs c₁`.
      have hprefix : (∃ ext_p, pevs c₂ = pevs c₁ ++ ext_p) ∨
          (∃ tail1, tail1 ≠ [] ∧ pevs c₁ = pevs c₂ ++ tail1) := by
        by_cases hle : (pevs c₁).length ≤ (pevs c₂).length
        · left
          refine ⟨(pevs c₂).drop (pevs c₁).length, ?_⟩
          have htk := congrArg (List.take (pevs c₁).length) hflat
          rw [List.take_left, List.take_append_of_le_length hle] at htk
          conv_lhs => rw [← List.take_append_drop (pevs c₁).length (pevs c₂), ← htk]
        · right
          refine ⟨(pevs c₁).drop (pevs c₂).length, ?_, ?_⟩
          · intro h0
            have := congrArg List.length h0
            simp at this; omega
          · have htk := congrArg (List.take (pevs c₂).length) hflat
            rw [List.take_append_of_le_length (by omega), List.take_left] at htk
            conv_lhs => rw [← List.take_append_drop (pevs c₂).length (pevs c₁), htk]
      -- Rule out `pevs c₂` being a strict prefix of `pevs c₁`!
      have hpevs_le : ∃ ext_p, pevs c₂ = pevs c₁ ++ ext_p := by
        rcases hprefix with h | ⟨tail1, hne1, heq1⟩
        · exact h
        · exfalso
          cases r₂ with
          | nil =>
            have hlen := congrArg List.length hflat
            rw [heq1] at hlen
            simp only [List.length_append, List.map_nil, List.flatten_nil, List.length_nil,
              Nat.add_zero] at hlen
            have hpos := List.length_pos_of_ne_nil hne1
            omega
          | cons d₂ r₂' =>
            have hend2 : ended c₂.proto = true := hL2.1.1
            have hpr : ProtoRel (proj (entries c₁.carried) ++ pevs c₂) c₂.proto := by
              rw [proto_eq_carried_append_pevs c₂]
              exact hcar.append (pevs c₂)
            have hend1_pre : ended (proj (entries c₁.carried) ++ pevs c₂) = true := by
              rw [ended_protoRel hpr]; exact hend2
            have hc1_eq : c₁.proto = (proj (entries c₁.carried) ++ pevs c₂) ++ tail1 := by
              rw [proto_eq_carried_append_pevs c₁, heq1, List.append_assoc]
            rw [hc1_eq] at hv1
            have hfalse := ended_prefix_false hv1 hne1
            rw [hend1_pre] at hfalse
            cases hfalse
      obtain ⟨ext_p, hext_p⟩ := hpevs_le
      -- Handle `ended c₁.proto = true` vs `ended c₁.proto = false`!
      have hc1_rel : (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto) ∧
          (ended c₁.proto = false →
            ∃ p₂ ext_p', ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p' ∧
              pevs c₂ = pevs c₁ ++ ext_p' ∧ ((c₁ :: r₁).getLast? = some c₁ →
                (∀ e ∈ ext_p', e ∈ rem₂) ∧
                ((∀ e ∈ rem₂, match e with | .received _ => False | _ => True) →
                  ¬ Superseded (r₂.map Inc.toConn)))) := by
        constructor
        · intro hend1
          have hext_nil : ext_p = [] := by
            by_contra hne
            have hc2_eq : c₂.proto = (proj (entries c₂.carried) ++ pevs c₁) ++ ext_p := by
              rw [proto_eq_carried_append_pevs c₂, hext_p, List.append_assoc]
            rw [hc2_eq] at hv2
            have hfalse := ended_prefix_false hv2 hne
            have hpr : ProtoRel c₁.proto (proj (entries c₂.carried) ++ pevs c₁) := by
              rw [proto_eq_carried_append_pevs c₁]
              exact hcar.append (pevs c₁)
            rw [← ended_protoRel hpr, hend1] at hfalse
            cases hfalse
          subst hext_nil
          rw [proto_eq_carried_append_pevs c₁, proto_eq_carried_append_pevs c₂, hext_p,
            List.append_nil]
          exact hcar.append (pevs c₁)
        · intro hne1
          refine ⟨proj (entries c₂.carried) ++ pevs c₁, ext_p, ?_, ?_, hext_p, ?_⟩
          · rw [proto_eq_carried_append_pevs c₁]
            exact hcar.append (pevs c₁)
          · rw [proto_eq_carried_append_pevs c₂, hext_p, List.append_assoc]
          · intro hlast1
            have hr1_nil : r₁ = [] := by
              cases r₁ with
              | nil => rfl
              | cons _ _ =>
                have := hL1.1.1
                rw [hne1] at this; cases this
            subst hr1_nil
            have hrem_eq : rem₂ = ext_p ++ (r₂.map pevs).flatten := by
              rw [hext_p, List.append_assoc] at hflat
              have h1 := List.append_cancel_left hflat
              simpa using h1
            refine ⟨fun e he => by rw [hrem_eq]; exact List.mem_append_left _ he, ?_⟩
            intro hno_rx hsup
            cases r₂ with
            | nil => cases hsup
            | cons d₂ r₂' =>
              cases r₂' with
              | nil => cases hsup
              | cons e₂ r₂'' =>
                simp only [List.map_cons, Superseded] at hsup
                have hd2_start : d₂.start = .reopened := hsup.1
                have hfol : Follows (b₂?.map Inc.toConn) c₂.toConn d₂.toConn := hL2.1
                have hnext2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .reopened := by
                  rcases hfol.2.1 with h | ⟨_, hf⟩
                  · exact h.symm.trans hd2_start
                  · rw [hd2_start] at hf; cases hf
                have hlast_rx : ∃ x, c₂.proto.getLast? = some (.received x) ∧ x.d.action = .reopen := by
                  unfold nextStart at hnext2
                  cases hg : c₂.toConn.proto.getLast? with
                  | none => rw [hg] at hnext2; cases hnext2
                  | some ev =>
                    rw [hg] at hnext2
                    cases ev with
                    | received x =>
                      simp only at hnext2
                      by_cases htl : x.d.action = .toListen
                      · simp [htl] at hnext2
                      · simp only [htl, ↓reduceIte] at hnext2
                        by_cases hre : x.d.action = .reopen
                        · exact ⟨x, rfl, hre⟩
                        · simp only [hre, ↓reduceIte] at hnext2; cases hnext2
                    | closed _ c0 =>
                      cases c0 with
                      | toListenTimeout => simp at hnext2
                      | hardIcmp passive => cases passive <;> simp at hnext2
                      | _ => simp at hnext2
                    | _ => simp at hnext2
                obtain ⟨x, hx_last, _⟩ := hlast_rx
                have hext_ne : ext_p ≠ [] := by
                  intro h0
                  have hpr : ProtoRel c₁.proto c₂.proto := by
                    rw [proto_eq_carried_append_pevs c₁, proto_eq_carried_append_pevs c₂, hext_p, h0,
                      List.append_nil]
                    exact hcar.append (pevs c₁)
                  have hend2 : ended c₂.proto = true := hfol.1
                  rw [← ended_protoRel hpr, hne1] at hend2; cases hend2
                have hx_mem : Event.received x ∈ ext_p := by
                  rw [proto_eq_carried_append_pevs c₂, hext_p, ← List.append_assoc,
                    List.getLast?_append_of_ne_nil _ hext_ne] at hx_last
                  exact List.mem_of_getLast? hx_last
                have hx_rem : Event.received x ∈ rem₂ := by
                  rw [hrem_eq]; exact List.mem_append_left _ hx_mem
                exact hno_rx (.received x) hx_rem
      -- Dispatch the `k`-th log of `c₁ :: r₁`.
      have hhead_pevs : ended c₁.proto = true → pevs c₂ = pevs c₁ := fun hend1 => by
        have h1 := (hc1_rel.1 hend1).length
        rw [proto_eq_carried_append_pevs c₁, proto_eq_carried_append_pevs c₂, hext_p] at h1
        simp only [List.length_append] at h1
        have hcar_len := hcar.length
        have h0 : ext_p.length = 0 := by omega
        rw [List.length_eq_zero_iff.mp h0, List.append_nil] at hext_p
        exact hext_p
      intro k c hc
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        right
        exact ⟨c₂, r₂, rfl, hsrel, fun hend1 => ⟨hc1_rel.1 hend1, hhead_pevs hend1⟩, hc1_rel.2⟩
      | succ k =>
        have hcr1 : r₁[k]? = some c := by simpa using hc
        cases r₁ with
        | nil => cases hcr1
        | cons d₁ r₁' =>
          have hend1 : ended c₁.proto = true := hL1.1.1
          have hrel12 : ProtoRel c₁.proto c₂.proto := hc1_rel.1 hend1
          have hpevs_eq : pevs c₁ = pevs c₂ := by
            have h1 := hrel12.length
            rw [proto_eq_carried_append_pevs c₁, proto_eq_carried_append_pevs c₂, hext_p] at h1
            simp only [List.length_append] at h1
            have hcar_len := hcar.length
            have h0 : ext_p.length = 0 := by omega
            rw [List.length_eq_zero_iff.mp h0] at hext_p
            simpa using hext_p.symm
          have hflat' : ((d₁ :: r₁').map pevs).flatten ++ rem₂ = (r₂.map pevs).flatten := by
            rw [← hpevs_eq] at hflat
            exact List.append_cancel_left hflat
          have hb_reop : (b₁?.map Inc.toConn).map (·.start.isReopened) =
              (b₂?.map Inc.toConn).map (·.start.isReopened) := by
            cases hb1 : b₁? <;> cases hb2 : b₂?
            · rfl
            · simp [hb1, hb2] at hbi
            · simp [hb1, hb2] at hbi
            · simp only [Option.map_some, Option.some.injEq, Conn.start]
              exact (hb _ _ hb1 hb2).2.1
          have hns : nextStart c₁.toConn (b₁?.map Inc.toConn) =
              nextStart c₂.toConn (b₂?.map Inc.toConn) :=
            nextStart_protoRel hst hrel12 hend1 hb_reop
          have hih_res := ih (some c₁) (some c₂) r₂ rem₂
            (fun x y hx hy => by
              cases hx; cases hy
              refine ⟨hst, hst_reop, hrel12, fun d₁' r₁'' hdeq hreop => ?_⟩
              cases hdeq
              have hfol1 := hL1.1.2.2
              rw [show d₁.toConn.start = d₁.start from rfl, hreop] at hfol1
              obtain ⟨x₁, y₁, m₁, hx₁, _⟩ := hfol1
              have hend2 : ended c₂.proto = true := by rw [← ended_protoRel hrel12]; exact hend1
              have hns1_reop : nextStart c₁.toConn (b₁?.map Inc.toConn) = .reopened := by
                rcases hL1.1.2.1 with h | ⟨_, hf⟩
                · exact h.symm.trans hreop
                · rw [hreop] at hf; cases hf
              have hns2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .reopened :=
                hns.symm.trans hns1_reop
              have hr2_ne : r₂ ≠ [] := by
                intro h0; subst h0
                rcases hLast2 c₂ (by simp) hend2 with h | h <;>
                  (rw [(nextStart_eq_reopened_iff _ _).mp hns2] at h; cases h)
              cases r₂ with
              | nil => exact absurd rfl hr2_ne
              | cons d₂ r₂' =>
                have hd2_reop : d₂.start = .reopened := by
                  rcases hL2.1.2.1 with h | ⟨hl, _⟩
                  · exact h.trans hns2
                  · rw [hns2] at hl; cases hl
                have hfol2 := hL2.1.2.2
                rw [show d₂.toConn.start = d₂.start from rfl, hd2_reop] at hfol2
                obtain ⟨x₂, y₂, m₂, hx₂, _⟩ := hfol2
                have hdrop_ne : ended c₁.proto.dropLast = false := by
                  have hne : c₁.proto ≠ [] := by
                    intro h0; rw [h0] at hend1; cases hend1
                  obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c₁.proto).resolve_left hne
                  rw [List.concat_eq_append] at hsp
                  have hdl : c₁.proto.dropLast = init := by
                    rw [hsp, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                      List.append_nil]
                  rw [hdl]
                  rw [hsp] at hv1
                  exact ended_prefix_false hv1 (by simp)
                exact ⟨⟨x₁, m₁, hx₁⟩, ⟨x₂, m₂, hx₂⟩, hdrop_ne⟩)
            ⟨fun _ => rfl, fun _ => rfl⟩
            hL1.2
            (by
              cases r₂ with
              | nil => trivial
              | cons _ _ => exact hL2.2)
            hRe1.2
            (by
              cases r₂ with
              | nil => trivial
              | cons _ _ => exact hRe2.2)
            (fun d hd hend => by
              apply hLast2 d _ hend
              cases r₂ with
              | nil => simp at hd
              | cons _ _ => simpa using hd)
            (fun c hc' => hOk1 c (List.mem_cons_of_mem _ hc'))
            (fun c hc' => hOk2 c (List.mem_cons_of_mem _ hc'))
            (fun c hc' => hCl1 c (List.mem_cons_of_mem _ hc'))
            (fun c hc' => hLs1 c (List.mem_cons_of_mem _ hc'))
            hflat'
            (by
              intro d₁' r₁'' hdeq
              cases hdeq
              have hns_listen_none : nextStart c₁.toConn (b₁?.map Inc.toConn) = .listen →
                  nextStart c₁.toConn none = .listen := fun h => h
              cases r₂ with
              | nil =>
                have hend2 : ended c₂.proto = true := by rw [← ended_protoRel hrel12]; exact hend1
                have hd1_car_proj : proj (entries d₁.carried) = [] := by
                  have hfol1 := hL1.1.2.2
                  rw [show d₁.toConn.start = d₁.start from rfl] at hfol1
                  rcases hLast2 c₂ (by simp) hend2 with hfr | hli
                  · have hns2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .fresh :=
                      (nextStart_eq_fresh_iff _ _).mpr hfr
                    have hns1 : nextStart c₁.toConn (b₁?.map Inc.toConn) = .fresh := hns.trans hns2
                    have hd1_fresh : d₁.start = .fresh := by
                      rcases hL1.1.2.1 with h | ⟨hl, _⟩
                      · exact h.trans hns1
                      · rw [hns1] at hl; cases hl
                    rw [hd1_fresh] at hfol1; rw [hfol1]; rfl
                  · have hns1_li : nextStart c₁.toConn (b₁?.map Inc.toConn) = .listen := by
                      have hns2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .listen := hli
                      exact hns.trans hns2
                    rcases hL1.1.2.1 with h | ⟨_, hd1_fr⟩
                    · have hd1_li : d₁.start = .listen := h.trans hns1_li
                      rw [hd1_li] at hfol1; rw [hfol1, proj_listenCarried]
                      exact hLs1 c₁ List.mem_cons_self (hns_listen_none hns1_li)
                    · rw [hd1_fr] at hfol1; rw [hfol1]; rfl
                have hd1_pevs : pevs d₁ = [] := by
                  simp only [List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil,
                    List.append_assoc, List.append_eq_nil_iff] at hflat'
                  exact hflat'.1
                have hd1_proto : d₁.proto = [] := by
                  rw [proto_eq_carried_append_pevs d₁, hd1_car_proj, hd1_pevs]; rfl
                have hr1'_nil : r₁' = [] := by
                  cases r₁' with
                  | nil => rfl
                  | cons _ _ =>
                    have := hL1.2.1.1
                    rw [show d₁.toConn.proto = d₁.proto from rfl, hd1_proto] at this
                    cases this
                exact Or.inr ⟨rfl, hr1'_nil, hd1_proto⟩
              | cons d₂ r₂' =>
                left
                have hfol1 := hL1.1.2.2
                have hfol2 := hL2.1.2.2
                rw [show d₁.toConn.start = d₁.start from rfl] at hfol1
                rw [show d₂.toConn.start = d₂.start from rfl] at hfol2
                by_cases hli : nextStart c₁.toConn (b₁?.map Inc.toConn) = .listen
                · have hli2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .listen := hns.symm.trans hli
                  have hd1_fl : d₁.start = .listen ∨ d₁.start = .fresh := by
                    rcases hL1.1.2.1 with h | ⟨_, hf⟩
                    · exact Or.inl (h.trans hli)
                    · exact Or.inr hf
                  have hd2_fl : d₂.start = .listen ∨ d₂.start = .fresh := by
                    rcases hL2.1.2.1 with h | ⟨_, hf⟩
                    · exact Or.inl (h.trans hli2)
                    · exact Or.inr hf
                  have hsp1 : proj (entries (startPrefix c₁.agreed c₁.log)) = [] :=
                    hLs1 c₁ List.mem_cons_self (hns_listen_none hli)
                  have hsp2 : proj (entries (startPrefix c₂.agreed c₂.log)) = [] := by
                    rw [← startPrefix_proj_protoRel hrel12]; exact hsp1
                  have hc1_nil : proj (entries d₁.carried) = [] := by
                    rcases hd1_fl with h | h <;> rw [h] at hfol1 <;> rw [hfol1]
                    · rw [proj_listenCarried]; exact hsp1
                    · rfl
                  have hc2_nil : proj (entries d₂.carried) = [] := by
                    rcases hd2_fl with h | h <;> rw [h] at hfol2 <;> rw [hfol2]
                    · rw [proj_listenCarried]; exact hsp2
                    · rfl
                  refine ⟨d₂, r₂', rfl, Or.inr ⟨hd1_fl, hd2_fl⟩, ?_, ?_⟩
                  · rw [hc1_nil, hc2_nil]; exact ProtoRel.refl []
                  · rw [hc1_nil]; rfl
                · have hd1_start : d₁.start = nextStart c₁.toConn (b₁?.map Inc.toConn) :=
                    hL1.1.2.1.resolve_right (fun ⟨hl, _⟩ => hli hl)
                  have hd2_start : d₂.start = nextStart c₂.toConn (b₂?.map Inc.toConn) :=
                    hL2.1.2.1.resolve_right (fun ⟨hl, _⟩ => hli (hns.trans hl))
                  have hdst : d₁.start = d₂.start := hd1_start.trans (hns.trans hd2_start.symm)
                  refine ⟨d₂, r₂', rfl, Or.inl hdst, ?_⟩
                  rw [← hdst] at hfol2
                  cases hds : d₁.start with
                  | fresh =>
                    rw [hds] at hfol1 hfol2
                    rw [hfol1, hfol2]
                    exact ⟨ProtoRel.refl [], rfl⟩
                  | listen => exact absurd (hd1_start.symm.trans hds) hli
                  | reopened =>
                    rw [hds] at hfol1 hfol2
                    obtain ⟨x₁, y₁, m₁, hx₁, hact1, hcar1⟩ := hfol1
                    obtain ⟨x₂, y₂, m₂, hx₂, hact2, hcar2⟩ := hfol2
                    obtain ⟨net_b1, hnet_b1, -, -⟩ := hOk1 c₁ List.mem_cons_self
                    obtain ⟨net_b2, hnet_b2, -, -⟩ := hOk2 c₂ List.mem_cons_self
                    have hrop1 := hRe1.1 hds net_b1 hnet_b1
                    have hrop2 := hRe2.1 (hdst.symm.trans hds) net_b2 hnet_b2
                    obtain ⟨x₁', y₁', tail₁', hx₁', hx1_reop, hop1, ht1, hbs1, har1⟩ := hrop1.2.2.1
                    obtain ⟨x₂', y₂', tail₂', hx₂', hx2_reop, hop2, ht2, hbs2, har2⟩ := hrop2.2.2.1
                    have hy1_eq : y₁ = y₁' := by
                      have hp1 : d₁.proto = .received y₁ :: pevs d₁ := by
                        rw [proto_eq_carried_append_pevs d₁, hcar1, reopenCarried_proj]; rfl
                      rw [hp1] at hop1; cases hop1; rfl
                    have hy2_eq : y₂ = y₂' := by
                      have hp2 : d₂.proto = .received y₂ :: pevs d₂ := by
                        rw [proto_eq_carried_append_pevs d₂, hcar2, reopenCarried_proj]; rfl
                      rw [hp2] at hop2; cases hop2; rfl
                    have hx_eq : x₁' = x₂' := by
                      have h2 : c₁.proto = c₂.proto ∨ 2 ≤ c₁.proto.length := by
                        rcases hrel12 with heq | ⟨u₁, u₂, tl, hu1, -, -, -, -, hua1, -, -, -, -⟩
                        · exact Or.inl heq
                        · right
                          cases tl with
                          | nil => rw [hu1] at hend1; simp [ended, withPrefix, withPrefixAux, hua1] at hend1
                          | cons _ _ => rw [hu1]; simp
                      have hgl := hrel12.getLast?_of_two h2
                      rw [hx₁', hx₂'] at hgl
                      cases hgl; rfl
                    subst hy1_eq; subst hy2_eq; subst hx_eq
                    have hsyn1 : y₁.seg.isSyn = true := by
                      have hne : c₁.proto ≠ [] := by intro h0; rw [h0] at hx₁'; cases hx₁'
                      obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c₁.proto).resolve_left hne
                      rw [List.concat_eq_append] at hsp
                      have : c₁.proto.getLast? = some last := by rw [hsp]; simp
                      rw [hx₁'] at this; cases this
                      have hev_x := hrop1.1.2.2.2.2.2.2.2.2.2.2 (init, .received x₁')
                        (by rw [hsp, withPrefix_snoc]; simp)
                      have hax := hev_x.received_action
                      cases hd : (discardsSyn x₁'.arrival || (x₁'.seg.header.flags.syn && net_b1.localGroup)) with
                      | false =>
                        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hax
                        obtain ⟨hinit_x, -, -, -⟩ := actionOk_reopen_isInitialSyn _ _ _ _ hax hx1_reop
                        have hseg : y₁.seg = x₁'.seg := by unfold Rx.seg; rw [har1]
                        rw [hseg]
                        unfold Segment.isInitialSyn at hinit_x
                        simp only [Bool.and_eq_true] at hinit_x
                        exact hinit_x.1
                      | true =>
                        simp only [hd, ↓reduceIte] at hax
                        rw [hx1_reop] at hax; cases hax
                    obtain ⟨hq1, hf1⟩ := hCl1 d₁ (List.mem_cons_of_mem _ List.mem_cons_self) y₁ m₁
                      ⟨hds, by rw [hcar1, reopenCarried_getLast]⟩
                    rw [hcar1, hcar2, reopenCarried_proj, reopenCarried_proj]
                    refine ⟨Or.inr ⟨y₁, y₂, [], rfl, rfl, ht1.trans ht2.symm, hbs1.trans hbs2.symm,
                      har1.trans har2.symm, hact1, hact2, hq1, hf1, hsyn1⟩, ?_⟩
                    simp [entries, proj, Entry.event?, ended, withPrefix, withPrefixAux, hact1]
                  | resumed _ =>
                    simp only [hds] at hfol1)
          rcases hih_res k c hcr1 with hemp' | ⟨c₂', rest₂', hsuf, hsr', he1, he2⟩
          · exact Or.inl hemp'
          · refine Or.inr ⟨c₂', rest₂', by simpa using hsuf, hsr', he1, ?_⟩
            · intro hne
              obtain ⟨p₂, ext_p', hpr, hpeq, owned, hnsup⟩ := he2 hne
              refine ⟨p₂, ext_p', hpr, hpeq, owned, fun hlast => hnsup (by simpa using hlast)⟩
    · -- `xs₂ = []`, `r₁ = []`, `c₁.proto = []`.
      intro k c hc
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        exact Or.inl hemp
      | succ k => simp at hc

/-- Index-by-index protocol alignment of a reading of `tl₁` with a reading of
`tl₁ ++ tl₂`: the `k`-th connection log of the first, if it has protocol
events, lines up with the `k`-th log of the second; they start alike, an
ended one has exactly the same own protocol events, and a live one is
extended on the right. -/
theorem recReads_proto_align_at {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl₁ tl₂ : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (h1 : RecReads cfgOf secret tolPpm cfg tl₁ xs₁ s₁ h₁)
    (h2 : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) xs₂ s₂ h₂)
    (hCl1 : AllReopenClean xs₁)
    (hLs1 : AllListenStartClean xs₁) :
    ∀ k c₁, xs₁[k]? = some c₁ →
      c₁.proto = [] ∨
      ∃ c₂ rest₂, xs₂.drop k = c₂ :: rest₂ ∧ StartRel c₁.start c₂.start ∧
        (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto ∧ pevs c₂ = pevs c₁) ∧
        (ended c₁.proto = false →
          ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p ∧
            pevs c₂ = pevs c₁ ++ ext_p ∧ (xs₁.getLast? = some c₁ →
              (∀ e ∈ ext_p, e ∈ proj (entries (tl₂.map Tagged.ev))) ∧
              ((∀ e ∈ proj (entries (tl₂.map Tagged.ev)), match e with | .received _ => False | _ => True) →
                ¬ Superseded (rest₂.map Inc.toConn)))) := by
  rcases h1 with ⟨⟨c10, r10, rfl, hst1, hcar1⟩, hL1, -, hRe1, -, hfl1, -, -, hOk1⟩
  rcases h2 with ⟨⟨c20, r20, rfl, hst2, hcar2⟩, hL2, -, hRe2, hLast2, hfl2, -, -, hOk2⟩
  have hflat : ((c10 :: r10).map pevs).flatten ++ proj (entries (tl₂.map Tagged.ev)) =
      ((c20 :: r20).map pevs).flatten := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← hfl1, ← hfl2,
      List.map_append, entries_append, proj_append]
  exact recReads_proto_align_aux none none (c10 :: r10) (c20 :: r20)
    (proj (entries (tl₂.map Tagged.ev)))
    (fun _ _ h => by cases h)
    Iff.rfl
    hL1 hL2 hRe1 hRe2 hLast2 hOk1 hOk2 hCl1 hLs1 hflat
    (by
      intro a b hab
      cases hab
      left
      have hst : c10.start = c20.start := hst1.trans hst2.symm
      refine ⟨c20, r20, rfl, Or.inl hst, ?_, ?_⟩
      · rw [hcar1, hcar2]; exact ProtoRel.refl []
      · rw [hcar1]; rfl)

/-- Top-level `RecReads` alignment theorem over `tl₁` and `tl₁ ++ tl₂`. -/
theorem recReads_proto_align_owned {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl₁ tl₂ : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (h1 : RecReads cfgOf secret tolPpm cfg tl₁ xs₁ s₁ h₁)
    (h2 : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) xs₂ s₂ h₂)
    (hCl1 : AllReopenClean xs₁)
    (hLs1 : AllListenStartClean xs₁) :
    ∀ c₁ ∈ xs₁,
      c₁.proto = [] ∨
      ∃ c₂ rest₂, c₂ :: rest₂ <:+ xs₂ ∧
        (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto) ∧
        (ended c₁.proto = false →
          ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p ∧
            pevs c₂ = pevs c₁ ++ ext_p ∧ (xs₁.getLast? = some c₁ →
              (∀ e ∈ ext_p, e ∈ proj (entries (tl₂.map Tagged.ev))) ∧
              ((∀ e ∈ proj (entries (tl₂.map Tagged.ev)), match e with | .received _ => False | _ => True) →
                ¬ Superseded (rest₂.map Inc.toConn)))) := by
  intro c₁ member
  obtain ⟨k, at₁⟩ := List.mem_iff_getElem?.mp member
  rcases recReads_proto_align_at h1 h2 hCl1 hLs1 k c₁ at₁ with empty | ⟨c₂, rest₂, dropped, -, closed, live⟩
  · exact Or.inl empty
  · exact Or.inr ⟨c₂, rest₂, dropped ▸ List.drop_suffix k xs₂, fun h => (closed h).1, live⟩

/-- Protocol alignment without the owned-event readback. -/
theorem recReads_proto_align {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl₁ tl₂ : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (h1 : RecReads cfgOf secret tolPpm cfg tl₁ xs₁ s₁ h₁)
    (h2 : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) xs₂ s₂ h₂)
    (hCl1 : AllReopenClean xs₁)
    (hLs1 : AllListenStartClean xs₁) :
    ∀ c₁ ∈ xs₁,
      c₁.proto = [] ∨
      ∃ c₂ rest₂, c₂ :: rest₂ <:+ xs₂ ∧
        (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto) ∧
        (ended c₁.proto = false →
          ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p ∧
            (xs₁.getLast? = some c₁ →
              (∀ e ∈ ext_p, e ∈ proj (entries (tl₂.map Tagged.ev))) ∧
              ((∀ e ∈ proj (entries (tl₂.map Tagged.ev)), match e with | .received _ => False | _ => True) →
                ¬ Superseded (rest₂.map Inc.toConn)))) := by
  intro c member
  rcases recReads_proto_align_owned h1 h2 hCl1 hLs1 c member with empty | ⟨d, tail, suffix, closed, live⟩
  · exact Or.inl empty
  · refine Or.inr ⟨d, tail, suffix, closed, ?_⟩
    intro endedFalse
    obtain ⟨proto, ext, rel, eq, _, final⟩ := live endedFalse
    exact ⟨proto, ext, rel, eq, final⟩

end Uniq
end HostCalls
end TcpProtoSpec
