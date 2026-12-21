import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusals
import StackProofs.Top.Glue.PollNativeStaticRoute4Replay

/-! Deterministic ordered IPv4 static-route lookup matching native `routes.lookup4`,
selected-row first-hop and expiry rules without universal broadcast-tie disjointness,
selected-row `.Never .NoRoute` refusal readback, and exact projections onto existing
empty-route and no-tie rules. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section OrderedIpv4RouteLookup

variable {R MB : Usize}

/-- Winning table entry for deterministic first-longest-prefix IPv4 route
selection at exact clock `now`: `idx` is the earliest index in `r4` among active
matching rows achieving the maximum prefix length, retaining the exact index,
row prefix, prefix length, expiry timestamp, and next-hop router. -/
structure OrderedRoute4Winner (r4 : List routes.Route4) (dst : BitVec 32)
    (now : Nat) (idx : Nat) (row : routes.Route4) : Prop where
  idx_lt : idx < r4.length
  row_eq : r4[idx]'idx_lt = row
  matches_at : routeMatches4 now dst (toSpecRoute4 row)
  longest : ∀ j (hj : j < r4.length),
    routeMatches4 now dst (toSpecRoute4 (r4[j]'hj)) →
    (r4[j]'hj).prefix_len.val ≤ row.prefix_len.val
  earliest : ∀ j (hj : j < idx),
    routeMatches4 now dst (toSpecRoute4 (r4[j]'(Nat.lt_trans hj idx_lt))) →
    (r4[j]'(Nat.lt_trans hj idx_lt)).prefix_len.val < row.prefix_len.val

/-- Deterministic ordered IPv4 static-route selection matching native
`routes.lookup4` at exact clock `now`. -/
def OrderedRoute4Match (r4 : List routes.Route4) (dst : BitVec 32) (now : Nat)
    (selected : Option U32) : Prop :=
  match selected with
  | none => ∀ r ∈ r4, ¬ routeMatches4 now dst (toSpecRoute4 r)
  | some nh => ∃ idx row, OrderedRoute4Winner r4 dst now idx row ∧ row.gateway = nh

theorem OrderedRoute4Winner.unique {r4 : List routes.Route4} {dst : BitVec 32} {now : Nat}
    {i₁ i₂ : Nat} {row₁ row₂ : routes.Route4}
    (w₁ : OrderedRoute4Winner r4 dst now i₁ row₁)
    (w₂ : OrderedRoute4Winner r4 dst now i₂ row₂) :
    i₁ = i₂ ∧ row₁ = row₂ := by
  have hle₁ : row₁.prefix_len.val ≤ row₂.prefix_len.val := by
    have := w₂.longest i₁ w₁.idx_lt (by rw [w₁.row_eq]; exact w₁.matches_at)
    rwa [w₁.row_eq] at this
  have hle₂ : row₂.prefix_len.val ≤ row₁.prefix_len.val := by
    have := w₁.longest i₂ w₂.idx_lt (by rw [w₂.row_eq]; exact w₂.matches_at)
    rwa [w₂.row_eq] at this
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := w₂.earliest i₁ hlt (by rw [w₁.row_eq]; exact w₁.matches_at)
      rw [w₁.row_eq] at this; omega
    · have := w₁.earliest i₂ hgt (by rw [w₂.row_eq]; exact w₂.matches_at)
      rw [w₂.row_eq] at this; omega
  subst hi
  exact ⟨rfl, w₁.row_eq.symm.trans w₂.row_eq⟩

theorem OrderedRoute4Match.unique {r4 : List routes.Route4} {dst : BitVec 32} {now : Nat}
    {s₁ s₂ : Option U32}
    (h₁ : OrderedRoute4Match r4 dst now s₁) (h₂ : OrderedRoute4Match r4 dst now s₂) :
    s₁ = s₂ := by
  cases s₁ with
  | none =>
    cases s₂ with
    | none => rfl
    | some nh₂ =>
      obtain ⟨_, row₂, w₂, _⟩ := h₂
      have hmem : row₂ ∈ r4 := w₂.row_eq ▸ List.getElem_mem w₂.idx_lt
      exact False.elim (h₁ row₂ hmem w₂.matches_at)
  | some nh₁ =>
    cases s₂ with
    | none =>
      obtain ⟨_, row₁, w₁, _⟩ := h₁
      have hmem : row₁ ∈ r4 := w₁.row_eq ▸ List.getElem_mem w₁.idx_lt
      exact False.elim (h₂ row₁ hmem w₁.matches_at)
    | some nh₂ =>
      obtain ⟨_, row₁, w₁, rfl⟩ := h₁
      obtain ⟨_, row₂, w₂, rfl⟩ := h₂
      have ⟨_, hrow⟩ := w₁.unique w₂
      rw [hrow]

/-- Every ordered IPv4 static-route selection satisfies unordered `LongestPrefixRoute4`. -/
theorem OrderedRoute4Match.toLongestPrefixRoute4 {r4 : List routes.Route4}
    {dst : BitVec 32} {now : Nat} {selected : Option U32}
    (h : OrderedRoute4Match r4 dst now selected) :
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (selected.map UScalar.bv) := by
  cases selected with
  | none =>
    intro r hmem hmatch
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
    exact h row hrow hmatch
  | some nh =>
    obtain ⟨idx, row, w, rfl⟩ := h
    refine ⟨toSpecRoute4 row, List.mem_map_of_mem (w.row_eq ▸ List.getElem_mem w.idx_lt),
      w.matches_at, rfl, ?_⟩
    intro r' hr' hm'
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hr'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow'
    exact w.longest j hj hm'

private def OrderedLpmInv4 (rs : List routes.Route4) (dst : BitVec 32) (now : Nat)
    (found : Bool) (bestLen : U8) (bestNh : U32) : Prop :=
  (found = false → ∀ r ∈ rs, ¬ routeMatches4 now dst (toSpecRoute4 r)) ∧
  (found = true → ∃ idx row, OrderedRoute4Winner rs dst now idx row ∧
    row.prefix_len = bestLen ∧ row.gateway = bestNh)

private theorem lookup4_loop_ordered_spec (s : Slice routes.Route4) (dst : U32) (now : U64)
    (lim : Usize) (hlim : lim.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool) (bl : U8) (bg : U32),
      lim.val - k.val ≤ n → k.val ≤ lim.val →
      OrderedLpmInv4 (s.val.take k.val) dst.bv now.val found bl bg →
      routes.lookup4_loop s dst now lim found bl bg k ⦃ p =>
        OrderedRoute4Match (s.val.take lim.val) dst.bv now.val
          (if p.1 then some p.2 else none) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k found bl bg hn hkle hinv
    rw [routes.lookup4_loop]
    have hge : ¬ k < lim := by scalar_tac
    have hkeq : k.val = lim.val := by omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [← hkeq]
    cases found with
    | false => exact hinv.1 rfl
    | true =>
      obtain ⟨idx, row, w, _, hnh⟩ := hinv.2 rfl
      exact ⟨idx, row, w, hnh⟩
  | succ n ih =>
    intro k found bl bg hn hkle hinv
    rw [routes.lookup4_loop]
    by_cases hlt : k < lim
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < lim.val := by scalar_tac
      have hks : k.val < s.length := by omega
      have htk_len : (s.val.take k.val).length = k.val := by
        rw [List.length_take]; simp only [Slice.length] at hks; omega
      step with Slice.index_usize_spec s k hks as ⟨r, hr⟩
      have htake_succ : s.val.take (k.val + 1) = s.val.take k.val ++ [r] := by
        rw [List.take_succ_eq_append_getElem (by simpa [Slice.length] using hks), ← hr]
      have hcond :
          (((r.expires_at > now) && (r.prefix_len <= 32#u8)) && (r.gateway != 0#u32)) = true ↔
            now.val < r.expires_at.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway.bv ≠ 0#32 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨by scalar_tac, by scalar_tac,
            fun e => h3 (UScalar.eq_of_val_eq (by show r.gateway.bv.toNat = (0#32).toNat; rw [e]))⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨by scalar_tac, by scalar_tac⟩, fun e => h3 (by rw [e]; rfl)⟩
      have hkeep_prev :
          (¬ routeMatches4 now.val dst.bv (toSpecRoute4 r) ∨
            (found = true ∧ r.prefix_len.val ≤ bl.val)) →
          OrderedLpmInv4 (s.val.take (k.val + 1)) dst.bv now.val found bl bg := by
        intro hskip
        rw [htake_succ]
        constructor
        · intro hf r' hr'
          rcases List.mem_append.mp hr' with hprev | hlast
          · exact hinv.1 hf r' hprev
          · rw [List.mem_singleton] at hlast; subst hlast
            rcases hskip with hnm | ⟨hft, _⟩
            · exact hnm
            · exact Bool.noConfusion (hf.symm.trans hft)
        · intro ht
          obtain ⟨idx, row, w, hplen, hnh⟩ := hinv.2 ht
          have hidx_lt' : idx < (s.val.take k.val ++ [r]).length := by
            rw [List.length_append]; have := w.idx_lt; omega
          refine ⟨idx, row, ?_, hplen, hnh⟩
          refine ⟨hidx_lt', by rw [List.getElem_append_left w.idx_lt]; exact w.row_eq,
            w.matches_at, ?_, ?_⟩
          · intro j hj hmj
            by_cases hjk : j < (s.val.take k.val).length
            · rw [List.getElem_append_left hjk] at hmj ⊢
              exact w.longest j hjk hmj
            · have hjeq : j = (s.val.take k.val).length := by
                rw [List.length_append, List.length_singleton] at hj; omega
              have hget : (s.val.take k.val ++ [r])[j]'hj = r := by
                rw [List.getElem_append_right (by omega)]; simp [hjeq]
              rw [hget] at hmj ⊢
              rcases hskip with hnm | ⟨_, hle⟩
              · exact False.elim (hnm hmj)
              · rw [hplen]; exact hle
          · intro j hj hmj
            have hjk : j < (s.val.take k.val).length := Nat.lt_trans hj w.idx_lt
            rw [List.getElem_append_left hjk] at hmj ⊢
            exact w.earliest j hj hmj
      have hstep :
          (if ((r.expires_at > now) && (r.prefix_len <= 32#u8)) && (r.gateway != 0#u32) then do
            let mask ← mask4 r.prefix_len
            let i ← lift (r.«prefix» &&& mask)
            let i1 ← lift (dst &&& mask)
            if i = i1 then
              if (¬ found) || (r.prefix_len > bl)
              then ok (true, r.prefix_len, r.gateway)
              else ok (found, bl, bg)
            else ok (found, bl, bg)
           else ok (found, bl, bg)) ⦃ st =>
            OrderedLpmInv4 (s.val.take (k.val + 1)) dst.bv now.val st.1 st.2.1 st.2.2 ⦄ := by
        by_cases hc : (((r.expires_at > now) && (r.prefix_len <= 32#u8)) && (r.gateway != 0#u32)) = true
        · simp only [hc, ↓reduceIte]
          obtain ⟨hexp, hplen, hgwne⟩ := hcond.mp hc
          step with IpLayerRoutes.mask4_bv r.prefix_len as ⟨mask, hmask⟩
          simp only [lift, bind_ok]
          have hbv1 : (r.«prefix» &&& mask).bv = r.«prefix».bv &&& cidrMask4 r.prefix_len.val := by
            rw [← hmask]; rfl
          have hbv2 : (dst &&& mask).bv = dst.bv &&& cidrMask4 r.prefix_len.val := by
            rw [← hmask]; rfl
          have heq_iff : (r.«prefix» &&& mask) = (dst &&& mask) ↔
              (r.«prefix».bv &&& cidrMask4 r.prefix_len.val) = (dst.bv &&& cidrMask4 r.prefix_len.val) := by
            rw [← hbv1, ← hbv2]
            exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
          by_cases hm : (r.«prefix» &&& mask) = (dst &&& mask)
          · have hrm : routeMatches4 now.val dst.bv (toSpecRoute4 r) :=
              ⟨hexp, hplen, hgwne, heq_iff.mp hm⟩
            simp only [hm, ↓reduceIte]
            by_cases hbetter : ((¬ found) || (r.prefix_len > bl)) = true
            · simp only [hbetter, ↓reduceIte, WP.spec_ok, OrderedLpmInv4, htake_succ]
              have hk_lt_app : k.val < (s.val.take k.val ++ [r]).length := by
                rw [List.length_append, List.length_singleton, htk_len]; omega
              have hget_k : (s.val.take k.val ++ [r])[k.val]'hk_lt_app = r := by
                rw [List.getElem_append_right (by rw [htk_len])]; simp [htk_len]
              have hearlier : ∀ j (hj : j < k.val),
                  routeMatches4 now.val dst.bv (toSpecRoute4 ((s.val.take k.val ++ [r])[j]'(Nat.lt_trans hj hk_lt_app))) →
                  ((s.val.take k.val ++ [r])[j]'(Nat.lt_trans hj hk_lt_app)).prefix_len.val < r.prefix_len.val := by
                intro j hj hmj
                have hjk : j < (s.val.take k.val).length := by rw [htk_len]; exact hj
                rw [List.getElem_append_left hjk] at hmj ⊢
                cases found with
                | false => exact False.elim (hinv.1 rfl _ (List.getElem_mem hjk) hmj)
                | true =>
                  have hgt : bl.val < r.prefix_len.val := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbetter
                    rcases hbetter with hnf | hgt'
                    · exact absurd trivial hnf
                    · scalar_tac
                  obtain ⟨_, row0, w0, hpl0, _⟩ := hinv.2 rfl
                  have hle0 := w0.longest j hjk hmj
                  rw [hpl0] at hle0; omega
              refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨k.val, r,
                ⟨hk_lt_app, hget_k, hrm, ?_, hearlier⟩, rfl, rfl⟩⟩
              intro j hj hmj
              by_cases hjk : j < k.val
              · exact Nat.le_of_lt (hearlier j hjk hmj)
              · have hjeq : j = k.val := by
                  rw [List.length_append, List.length_singleton, htk_len] at hj; omega
                subst hjeq; rw [hget_k]
            · simp only [hbetter, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              have hft : found = true := by
                cases found with
                | false => simp at hbetter
                | true => rfl
              have hle_bl : r.prefix_len.val ≤ bl.val := by
                subst hft
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbetter
                scalar_tac
              exact hkeep_prev (Or.inr ⟨hft, hle_bl⟩)
          · simp only [hm, ↓reduceIte, WP.spec_ok]
            exact hkeep_prev (Or.inl fun h => hm (heq_iff.mpr h.2.2.2))
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact hkeep_prev (Or.inl fun h => hc (hcond.mpr ⟨h.1, h.2.1, h.2.2.1⟩))
      step with hstep as ⟨f1, bl1, bg1, hst⟩
      step as ⟨k1, hk1⟩
      exact ih k1 f1 bl1 bg1 (by omega) (by omega) (by rw [hk1]; exact hst)
    · have hkeq : k.val = lim.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← hkeq]
      cases found with
      | false => exact hinv.1 rfl
      | true =>
        obtain ⟨idx, row, w, _, hnh⟩ := hinv.2 rfl
        exact ⟨idx, row, w, hnh⟩

/-- Exact ordered specification of native `routes.lookup4`: returns the unique
`OrderedRoute4Match` on the active table slice at exact clock `now`. -/
theorem lookup4_ordered_spec (s : Slice routes.Route4) (len : Usize) (dst : U32) (now : U64) :
    ∃ selected, routes.lookup4 s len dst now = ok selected ∧
      OrderedRoute4Match (s.val.take len.val) dst.bv now.val selected := by
  have hspec : routes.lookup4 s len dst now ⦃ selected =>
      OrderedRoute4Match (s.val.take len.val) dst.bv now.val selected ⦄ := by
    unfold routes.lookup4
    dsimp only
    let lim : Usize := if len < Slice.len s then len else Slice.len s
    have hlim_le : lim.val ≤ s.length := by
      dsimp only [lim]; split_ifs with h <;> [scalar_tac; exact le_refl _]
    have htake_eq : s.val.take lim.val = s.val.take len.val := by
      dsimp only [lim]
      split_ifs with h
      · rfl
      · have hge : s.val.length ≤ len.val := by
          have : s.length ≤ len.val := by scalar_tac
          simpa [Slice.length] using this
        show s.val.take s.val.length = s.val.take len.val
        rw [List.take_length, List.take_of_length_le hge]
    have hlim_step : (if len < Slice.len s then ok len else ok (Slice.len s)) ⦃ r => r = lim ⦄ := by
      dsimp only [lim]; split_ifs <;> simp [WP.spec_ok]
    step with hlim_step as ⟨lim', hlim'⟩
    have hinit : OrderedLpmInv4 (s.val.take (0#usize).val) dst.bv now.val false 0#u8 0#u32 := by
      simp [OrderedLpmInv4]
    have hlim'_le : lim'.val ≤ s.length := by rw [hlim']; exact hlim_le
    step with lookup4_loop_ordered_spec s dst now lim' hlim'_le lim'.val 0#usize false 0#u8 0#u32
      (by simp) (by simp) hinit as ⟨pf, pg, hp⟩
    rw [hlim', htake_eq] at hp
    cases pf with
    | false => simpa [WP.spec_ok] using hp
    | true => simpa [WP.spec_ok] using hp
  exact ok_of_spec hspec

/-- Deterministic evaluation of native `routes.lookup4` from any `OrderedRoute4Match`
witness on the active table prefix. -/
theorem lookup4_eq_of_orderedRoute4Match (s : Slice routes.Route4) (len : Usize)
    (dst : U32) (now : U64) {expected : Option U32}
    (h : OrderedRoute4Match (s.val.take len.val) dst.bv now.val expected) :
    routes.lookup4 s len dst now = ok expected := by
  obtain ⟨selected, hrun, hord⟩ := lookup4_ordered_spec s len dst now
  rw [hord.unique h] at hrun
  exact hrun

/-- Under `IpNativeEvolvedInv`, native `Host.next_hop4_for_at` uses the exact
deterministic `OrderedRoute4Match` from `routes.lookup4` at clock `now`,
retaining on-link and Redirect precedence and broadcast refusal of the selected row. -/
theorem ipNative_next_hop4_at_ordered_lookup
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (own : OwnSource4 (ipMem R MB) s.host src) :
    ∃ selected : Option U32,
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len dst now = ok selected ∧
      OrderedRoute4Match r4 dst.bv now.val selected ∧
      Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now =
        ok (hop4WithStatic c e4 (redirOf s.host) selected src dst tos) := by
  obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
  obtain ⟨selected, tableRun, _, hopSpec⟩ := next_hop4_for_at_static_lookup_spec
    (ipMem R MB) s.host addrs s.host.routes4.to_slice read bound rfl src dst tos now own
  obtain ⟨selected', tableRun', hord⟩ :=
    lookup4_ordered_spec s.host.routes4.to_slice s.host.routes4_len dst now
  obtain rfl := Library.ok_inj (tableRun.symm.trans tableRun')
  have rows : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
    simpa only [Array.val_to_slice, liveRoutes4] using inv.routes4Take
  rw [rows] at hord
  obtain ⟨hop, hopRun, hopEq⟩ := ok_of_spec hopSpec
  rw [inv.cfgEq, entries] at hopEq
  exact ⟨selected, tableRun, hord, by rw [hopRun, hopEq]⟩

/-- Selected-row first-hop rule at exact clock `now`: identical to
`FirstHopWithStatic`, except IPv4 static routing uses deterministic
`OrderedRoute4Match` (earliest qualifying longest-prefix row) instead of
unordered `LongestPrefixRoute4`. -/
inductive OrderedFirstHopWithStatic (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (st : HostPaths) (now : Nat) (k : PathKey) : List UInt8 → Prop where
  | onLink (here : direct cfg k.ipv6 k.source k.destination = true) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k k.destination
  | cached (e : RouteEntry) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (found : st.route k = some e) (usable : ¬ Replaceable cfg st k.ipv6 e.gateway)
      (legal : LinkBroadcastLegal cfg k e.gateway) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k e.gateway
  | static4 (nh : U32) (v4 : k.ipv6 = false)
      (remote : direct cfg false k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → Replaceable cfg st false e.gateway)
      (matched : OrderedRoute4Match r4 (addr4 k.destination) now (some nh))
      (legal : LinkBroadcastLegal cfg k (natBytes 4 nh.val)) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k (natBytes 4 nh.val)
  | static6 (nh : BitVec 128) (v6 : k.ipv6 = true)
      (remote : direct cfg true k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → Replaceable cfg st true e.gateway)
      (matched : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 k.destination) now (some nh))
      (legal : LinkBroadcastLegal cfg k (natBytes 16 nh.toNat)) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k (natBytes 16 nh.toNat)
  | byDefault (g : List UInt8) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → Replaceable cfg st k.ipv6 e.gateway)
      (noStatic : if k.ipv6 then
          LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 k.destination) now none
        else OrderedRoute4Match r4 (addr4 k.destination) now none)
      (listed : g ∈ defaultGateways cfg k.ipv6) (usable : ¬ Replaceable cfg st k.ipv6 g)
      (legal : LinkBroadcastLegal cfg k g) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k g

/-- Ordered ICMPv4 Time Exceeded reply validity under deterministic
`OrderedFirstHopWithStatic` at exact clock `now`. -/
def OrderedExpire4ReplyOk (c₀ : Config) (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (paths : HostPaths) (now : Nat) (z : Zero)
    (owe : List StackBoundary.Frame) : Prop :=
  owe ≠ [] ∧ ¬ Whole.zeroNoErrorAbout4 z ∧ ∃ out x,
    Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out x ∧
    Whole.Carries4Reply (min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram out))) out owe ∧
    ∀ f ∈ owe, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
      OrderedFirstHopWithStatic cfg r4 r6 paths now (Whole.key4 f.bytes) f.nextHop

/-- Forward soundness: every ordered first hop is a `FirstHopWithStatic`. -/
theorem OrderedFirstHopWithStatic.toFirstHopWithStatic {cfg : HostConfig}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {st : HostPaths}
    {now : Nat} {k : PathKey} {hop : List UInt8}
    (h : OrderedFirstHopWithStatic cfg r4 r6 st now k hop) :
    FirstHopWithStatic cfg r4 r6 st now k hop := by
  cases h with
  | onLink here => exact .onLink here
  | cached e remote found usable legal => exact .cached e remote found usable legal
  | static4 nh v4 remote noEntry matched legal =>
    have hbv : nh.bv.toNat = nh.val := rfl
    exact hbv ▸ .static4 nh.bv v4 remote noEntry matched.toLongestPrefixRoute4 (hbv.symm ▸ legal)
  | static6 nh v6 remote noEntry matched legal =>
    exact .static6 nh v6 remote noEntry matched legal
  | byDefault _ remote noEntry noStatic listed usable legal =>
    refine .byDefault hop remote noEntry ?_ listed usable legal
    cases hk : k.ipv6 with
    | true => simpa [hk] using noStatic
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at noStatic ⊢
      exact noStatic.toLongestPrefixRoute4

/-- Forward soundness: every `OrderedExpire4ReplyOk` satisfies `Expire4ReplyOk`. -/
theorem OrderedExpire4ReplyOk.toExpire4ReplyOk {c₀ : Config} {cfg : HostConfig}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {paths : HostPaths}
    {now : Nat} {z : Zero} {owe : List StackBoundary.Frame}
    (h : OrderedExpire4ReplyOk c₀ cfg r4 r6 paths now z owe) :
    Expire4ReplyOk c₀ cfg r4 r6 paths now z owe := by
  obtain ⟨hne, owed, out, x, herr, hcar, hfw⟩ := h
  exact ⟨hne, owed, out, x, herr, hcar, fun f hf =>
    ⟨(hfw f hf).1, (hfw f hf).2.1, (hfw f hf).2.2.toFirstHopWithStatic⟩⟩

/-- Empty-route projection: when `r4 = []`, `OrderedFirstHopWithStatic` coincides
with `FirstHopWithStatic` (and `FirstHop` on IPv4 keys). -/
theorem orderedFirstHopWithStatic_v4_nil_iff (cfg : HostConfig) (r6 : List routes.Route6)
    (st : HostPaths) (now : Nat) (k : PathKey) (hk : k.ipv6 = false) (hop : List UInt8) :
    OrderedFirstHopWithStatic cfg [] r6 st now k hop ↔
      FirstHopWithStatic cfg [] r6 st now k hop := by
  constructor
  · exact OrderedFirstHopWithStatic.toFirstHopWithStatic
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | static4 _ _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute4] at matched
      obtain ⟨_, hm, _⟩ := matched; cases hm
    | static6 _ hv6 => rw [hk] at hv6; cases hv6
    | byDefault _ remote noEntry _ listed usable legal =>
      refine .byDefault hop remote noEntry ?_ listed usable legal
      rw [hk]; simp only [Bool.false_eq_true, ↓reduceIte]; intro r hr; cases hr

/-- Empty-route projection for IPv4 reassembly timeout replies. -/
theorem orderedExpire4ReplyOk_nil_iff (c₀ : Config) (cfg : HostConfig)
    (r6 : List routes.Route6) (paths : HostPaths) (now : Nat) (z : Zero)
    (owe : List StackBoundary.Frame) :
    OrderedExpire4ReplyOk c₀ cfg [] r6 paths now z owe ↔
      Expire4ReplyOk c₀ cfg [] r6 paths now z owe := by
  constructor
  · exact OrderedExpire4ReplyOk.toExpire4ReplyOk
  · rintro ⟨hne, owed, out, x, herr, hcar, hfw⟩
    refine ⟨hne, owed, out, x, herr, hcar, fun f hf =>
      ⟨(hfw f hf).1, (hfw f hf).2.1, ?_⟩⟩
    exact (orderedFirstHopWithStatic_v4_nil_iff cfg r6 paths now (Whole.key4 f.bytes) rfl f.nextHop).mpr
      (hfw f hf).2.2

/-- No-tie projection: under `Routes4NoBcastTie e4 r4`, existence of an ordered
IPv4 first hop is equivalent to existence of an unordered `FirstHopWithStatic`. -/
theorem exists_orderedFirstHopWithStatic_iff_of_noBcastTie
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {st : HostPaths} {now : Nat} {k : PathKey} (hk : k.ipv6 = false)
    (htie : Routes4NoBcastTie e4 r4) :
    (∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st now k hop) ↔
      (∃ hop, FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st now k hop) := by
  constructor
  · rintro ⟨hop, h⟩; exact ⟨hop, h.toFirstHopWithStatic⟩
  · rintro ⟨hop, h⟩
    cases h with
    | onLink here => exact ⟨k.destination, .onLink here⟩
    | cached e remote found usable legal => exact ⟨e.gateway, .cached e remote found usable legal⟩
    | static6 _ hv6 => rw [hk] at hv6; cases hv6
    | byDefault _ remote noEntry noStatic listed usable legal =>
      refine ⟨hop, .byDefault hop remote noEntry ?_ listed usable legal⟩
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at noStatic ⊢
      intro r hr; exact noStatic (toSpecRoute4 r) (List.mem_map_of_mem hr)
    | static4 gw v4 remote noEntry matched legal =>
      have hexWin : ∃ idx row, OrderedRoute4Winner r4 (addr4 k.destination) now idx row := by
        have hP : ∃ idx, ∃ hlt : idx < r4.length,
            routeMatches4 now (addr4 k.destination) (toSpecRoute4 (r4[idx]'hlt)) ∧
            ∀ j (hj : j < r4.length),
              routeMatches4 now (addr4 k.destination) (toSpecRoute4 (r4[j]'hj)) →
              (r4[j]'hj).prefix_len.val ≤ (r4[idx]'hlt).prefix_len.val := by
          obtain ⟨r, hr, hm, _, hlong⟩ := matched
          obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
          obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hrow
          exact ⟨idx, hlt, hm, fun j hj hmj => hlong _ (List.mem_map_of_mem (List.getElem_mem hj)) hmj⟩
        let idx := Nat.find hP
        obtain ⟨hlt, hmat, hlong⟩ := Nat.find_spec hP
        refine ⟨idx, r4[idx]'hlt, hlt, rfl, hmat, hlong, ?_⟩
        intro j hj hmj
        have hle := hlong j (Nat.lt_trans hj hlt) hmj
        by_contra hnotlt
        have heq : (r4[j]'(Nat.lt_trans hj hlt)).prefix_len.val = (r4[idx]'hlt).prefix_len.val := by
          dsimp only [idx] at hnotlt ⊢; omega
        exact Nat.find_min hP hj ⟨Nat.lt_trans hj hlt, hmj, fun m hm hmm => by rw [heq]; exact hlong m hm hmm⟩
      obtain ⟨idx, row, w⟩ := hexWin
      have hord : OrderedRoute4Match r4 (addr4 k.destination) now (some row.gateway) := ⟨idx, row, w, rfl⟩
      have hlpm := hord.toLongestPrefixRoute4
      have htie_eq := htie (addr4 k.destination) now row.gateway.bv gw hlpm matched
      let gwU : U32 := UScalar.ofNat gw.toNat (by have := gw.isLt; change gw.toNat ≤ 4294967295; omega)
      have hnb_gw : bcastHop4 e4 gwU = false :=
        not_bcastHop4_of_legal c e4 e6 g4 g6 k v4 remote gwU (by simpa [gwU] using legal)
      have hrow_eq : UScalar.ofNat row.gateway.bv.toNat
          (by have := row.gateway.bv.isLt; change row.gateway.bv.toNat ≤ 4294967295; omega) = row.gateway :=
        UScalar.eq_of_val_eq (by simp)
      have hnb_row : bcastHop4 e4 row.gateway = false := by
        rw [← hrow_eq, htie_eq]; exact hnb_gw
      exact ⟨natBytes 4 row.gateway.val,
        .static4 row.gateway v4 remote noEntry hord
          (legal_of_not_bcastHop4 c e4 e6 g4 g6 k v4 row.gateway hnb_row)⟩

/-- No-tie projection for IPv4 reassembly timeout reply existence: under
`Routes4NoBcastTie e4 r4`, `OrderedExpire4ReplyOk` exists iff `Expire4ReplyOk` exists. -/
theorem exists_orderedExpire4ReplyOk_iff_of_noBcastTie
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {paths : HostPaths} {now : Nat} {z : Zero}
    (htie : Routes4NoBcastTie e4 r4) :
    (∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 paths now z fs) ↔
      (∃ fs, Expire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 paths now z fs) := by
  constructor
  · rintro ⟨fs, h⟩; exact ⟨fs, h.toExpire4ReplyOk⟩
  · rintro ⟨fs, hne, owed, out, x, herr, hcar, hfw⟩
    have hrew : ∀ f ∈ fs, ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now
        (Whole.key4 f.bytes) hop := fun f hf =>
      (exists_orderedFirstHopWithStatic_iff_of_noBcastTie (c := c) (e4 := e4) (e6 := e6)
        (g4 := g4) (g6 := g6) rfl htie).mpr ⟨f.nextHop, (hfw f hf).2.2⟩
    let fs' : List StackBoundary.Frame := fs.map fun f =>
      if hf : f ∈ fs then { f with nextHop := Classical.choose (hrew f hf) } else f
    have hcar' : Whole.Carries4Reply
        (min (hostOf c e4 e6 g4 g6).mtu4 (paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key4Datagram out)))
        out fs' := by
      rcases hcar with ⟨f0, rfl, hc0, hsz0⟩ | ⟨lim, dgs, hfrag, hlen, hzip⟩
      · left
        have hf0 : f0 ∈ [f0] := List.mem_cons_self
        refine ⟨{ f0 with nextHop := Classical.choose (hrew f0 hf0) },
          by simp [fs', hf0], ⟨hc0.1, hc0.2⟩, hsz0⟩
      · right
        refine ⟨lim, dgs, hfrag, by simp [fs', hlen], ?_⟩
        intro p hp
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp
        have hj_d : j < dgs.length := by rw [List.length_zip, List.length_map] at hj; omega
        have hj_f : j < fs.length := by rw [List.length_zip, List.length_map] at hj; omega
        have hmem_f : fs[j]'hj_f ∈ fs := List.getElem_mem hj_f
        have horig : (dgs[j]'hj_d, fs[j]'hj_f) ∈ dgs.zip fs := by
          have hz : j < (dgs.zip fs).length := by rw [List.length_zip]; omega
          rw [← List.getElem_zip (l := dgs) (l' := fs) (i := j) (h := hz)]
          exact List.getElem_mem hz
        have hzp := hzip _ horig
        have hp_eq : p = (dgs[j]'hj_d, { fs[j]'hj_f with nextHop := Classical.choose (hrew (fs[j]'hj_f) hmem_f) }) := by
          rw [← hget, List.getElem_zip]; simp [fs', hmem_f]
        rw [hp_eq]
        exact ⟨⟨hzp.1.1, hzp.1.2⟩, hzp.2⟩
    refine ⟨fs', by simp [fs', hne], owed, out, x, herr, hcar', ?_⟩
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    simp only [hf, ↓reduceDIte]
    exact ⟨(hfw f hf).1, (hfw f hf).2.1, Classical.choose_spec (hrew f hf)⟩

end OrderedIpv4RouteLookup

#print axioms OrderedRoute4Winner.unique
#print axioms OrderedRoute4Match.unique
#print axioms OrderedRoute4Match.toLongestPrefixRoute4
#print axioms lookup4_ordered_spec
#print axioms lookup4_eq_of_orderedRoute4Match
#print axioms ipNative_next_hop4_at_ordered_lookup
#print axioms OrderedFirstHopWithStatic.toFirstHopWithStatic
#print axioms OrderedExpire4ReplyOk.toExpire4ReplyOk
#print axioms orderedFirstHopWithStatic_v4_nil_iff
#print axioms orderedExpire4ReplyOk_nil_iff
#print axioms exists_orderedFirstHopWithStatic_iff_of_noBcastTie
#print axioms exists_orderedExpire4ReplyOk_iff_of_noBcastTie

end StackGlue.Poll
