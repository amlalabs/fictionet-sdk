import IpLayer.Lemmas.AnyIpOff
import IpLayer.Lemmas.Send.Wrap4NoRoutes

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

This file: `header_for_v4_run`, `bind_eq_ok_elim`, `header_any_ip4_oversize`, `header_ipv4_path_oversize`, `header_spec_v4`, `ipv6_built_bytes_ge`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

/-- Read back the translated IPv4 header decision at the current path limit. -/
theorem header_for_v4_run {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (c : Config)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (sa da : Std.Array U8 4#usize)
    (hcfg : s.host.config = c) (hsrc_eq : rq.source = .V4 sa)
    (hdst_eq : rq.destination = .V4 da) (most4 : U32)
    (cap : Host.payload_max4 mem s.host (core.num.U32.from_be_bytes da) = ok most4) :
    let src32 := core.num.U32.from_be_bytes sa
    let dst32 := core.num.U32.from_be_bytes da
    let ttl := rq.hop_limit.getD c.hop_limit
    let boot4 : Bool := rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
      decide (dst32 = core.num.U32.MAX)
    Host.header_for mem s.host rq =
        ((if ttl = 0#u8 then ok (.Never .Arguments)
         else do
           let i ← src32 >>> 24#i32
           if i = 0#u32 then
             if boot4 = true then do
               let i1 ← dst32 >>> 24#i32
               if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
               else do
                 let hop ← Host.next_hop4_for mem s.host src32 dst32 rq.tos
                 match hop with
                 | none => ok (.Never .NoRoute)
                 | some next_hop =>
                   if rq.payload > most4 then ok (.Never .TooLarge)
                   else do
                     let i2 ← fictionet_interface_datagrams.length v4.HEADER
                     let i3 ← i2 + rq.payload
                     ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)
             else ok (.Never .Arguments)
           else do
             let b ← Host.holds4 mem s.host src32
             if b = true then do
               let i1 ← dst32 >>> 24#i32
               if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
               else do
                 let hop ←
                   match s.host.last4.2 with
                   | none => Host.next_hop4_for mem s.host src32 dst32 rq.tos
                   | some nh =>
                     if s.host.last4.1 = dst32 then do
                       let a ← fictionet_core.addresses.Address.v4 nh
                       ok (some a)
                     else Host.next_hop4_for mem s.host src32 dst32 rq.tos
                 match hop with
                 | none => ok (.Never .NoRoute)
                 | some next_hop =>
                   if rq.payload > most4 then ok (.Never .TooLarge)
                   else do
                     let i2 ← fictionet_interface_datagrams.length v4.HEADER
                     let i3 ← i2 + rq.payload
                     ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)
             else do
               let b1 ← v4.Host.any_ip_ours4 mem s.host src32
               if b1 = true then Host.header_any_ip4 mem s.host rq dst32
               else ok (.Never .Arguments)) :
          Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
            fictionet_interface_datagrams.SendRefusal)) := by
  dsimp only
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  set ttl := rq.hop_limit.getD c.hop_limit
  set boot4 : Bool := rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
    decide (dst32 = core.num.U32.MAX)
  let fallback := Host.next_hop4_for_at mem s.host src32 dst32 rq.tos s.host.now
  let cached :=
    match s.host.last4.2 with
    | none => fallback
    | some nh => if s.host.last4.1 = dst32 then ok (some nh) else fallback
  let toAddress (hop : Option U32) : Result (Option fictionet_core.addresses.Address) :=
    match hop with
    | none => ok none
    | some nh => do
      let a ← fictionet_core.addresses.Address.v4 nh
      ok (some a)
  have fallbackAddress :
      (fallback >>= toAddress) = Host.next_hop4_for mem s.host src32 dst32 rq.tos := rfl
  have cachedAddress : (cached >>= toAddress) =
      (match s.host.last4.2 with
       | none => Host.next_hop4_for mem s.host src32 dst32 rq.tos
       | some nh =>
         if s.host.last4.1 = dst32 then do
           let a ← fictionet_core.addresses.Address.v4 nh
           ok (some a)
         else Host.next_hop4_for mem s.host src32 dst32 rq.tos) := by
    unfold cached
    cases s.host.last4.2 with
    | none => exact fallbackAddress
    | some nh =>
      by_cases hit : s.host.last4.1 = dst32
      · simp only [hit, ↓reduceIte, bind_tc_ok, toAddress]
      · simp only [hit, ↓reduceIte, fallbackAddress]
  have cacheKept : { s.host with last4 := s.host.last4 } = s.host := by
    cases s.host
    rfl
  have tail (raw : Result (Option U32)) (limit : Option U8) :
      (do
        let (cache, hop) ← (do let next ← raw; ok (s.host.last4, next))
        let address ← toAddress hop
        let most ← Host.payload_max4 mem { s.host with last4 := cache } dst32
        header_to
          { rq with source := .V4 sa, destination := .V4 da, hop_limit := limit, options := () }
          v4.HEADER most address) =
      (do
        let address ← raw >>= toAddress
        header_to rq v4.HEADER most4 address) := by
    simp only [bind_tc_eq, Std.bind_assoc, bind_ok, cacheKept, cap]
    rfl
  have ttlEq : rq.hop_limit.getD s.host.config.hop_limit = ttl := by simp [ttl, hcfg]
  have sendKept (limit : Option U8) (kept : rq.hop_limit = limit) :
      ({ rq with source := .V4 sa, destination := .V4 da, hop_limit := limit, options := () } :
        fictionet_interface_datagrams.IpSend U32 Unit) = rq := by
    cases rq
    simp only at hsrc_eq hdst_eq kept
    subst hsrc_eq hdst_eq kept
    rfl
  unfold Host.header_for
  rw [hdst_eq, hsrc_eq]
  cases hhl : rq.hop_limit <;> simp only [bind_ok]
  all_goals
    change (if (_ : U8) = 0#u8 then _ else _) = _
    simp only [hhl, Option.getD] at ttlEq
    rw [ttlEq]
    by_cases ht0 : ttl = 0#u8
    · simp [ht0]
    · simp only [ht0, ↓reduceIte, lift, bind_ok]
      congr 1
      funext i
      by_cases hi0 : i = 0#u32
      · simp only [hi0, ↓reduceIte, initialization4, bind_ok]
        change (if boot4 = true then _ else _) = _
        by_cases boot : boot4 = true
        · simp only [boot, ↓reduceIte]
          congr 1
          funext first
          by_cases rejected : (decide (first = 0#u32) || decide (first = 127#u32)) = true
          · simp [rejected]
          · rw [ite_eq_right rejected, ite_eq_right rejected, ← fallbackAddress]
            exact tail fallback none
        · simp [boot]
      · simp only [hi0, ↓reduceIte]
        congr 1
        funext ownsSource
        cases ownsSource
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [sendKept _ ?kept]
          case kept => first | exact hhl | rw [hhl, ttlEq]
        · simp only [↓reduceIte]
          congr 1
          funext first
          by_cases rejected : (decide (first = 0#u32) || decide (first = 127#u32)) = true
          · simp [rejected]
          · rw [ite_eq_right rejected, ite_eq_right rejected, ← cachedAddress]
            rcases hlast : s.host.last4 with ⟨dest, hop⟩
            have capCached : Host.payload_max4 mem { s.host with last4 := (dest, hop) } dst32 =
                ok most4 := by
              rw [← hlast, cacheKept]
              exact cap
            cases hop <;>
              simp [cached, hlast, fallback, toAddress, src32, dst32, bind_tc_eq, Std.bind_assoc,
                header_to, capCached] <;> rfl

theorem bind_eq_ok_elim {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m
  · rename_i a; exact ⟨a, rfl, by simpa only [bind_tc_ok] using h⟩
  · simp_all
  · simp_all

/-- A header `Host.header_any_ip4` gives for a probe of `probe` octets
refuses a payload over the destination's path limit. -/
theorem header_any_ip4_oversize {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (dst probe : U32)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Host.header_any_ip4 mem h { rq with payload := probe } dst = ok (.Now hd))
    (most4 : U32) (cap : Host.payload_max4 mem h dst = ok most4)
    (oversize : rq.payload > most4) :
    Host.header_any_ip4 mem h rq dst = ok (.Never .TooLarge) := by
  unfold Host.header_any_ip4 at route ⊢
  obtain ⟨first, shifted, route⟩ := bind_eq_ok_elim route
  rw [shifted, bind_ok]
  split at route
  · simp at route
  rename_i valid
  simp only [valid, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨found, routed, route⟩ := bind_eq_ok_elim route
  rw [routed, bind_ok]
  obtain ⟨hop, addressed, route⟩ := bind_eq_ok_elim route
  rw [addressed, bind_ok]
  rw [cap, bind_ok] at route ⊢
  unfold header_to at route ⊢
  cases hop with
  | none => simp at route
  | some nh => simp only [oversize, ↓reduceIte]

/-- Once the native IPv4 header accepts the source and route, a payload
over the learned path limit is refused before packet construction. -/
theorem header_ipv4_path_oversize {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (sa da : Std.Array U8 4#usize)
    (hsrc : rq.source = .V4 sa) (hdst : rq.destination = .V4 da)
    (probe : U32) (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s { rq with payload := probe } = ok (.Now hd))
    (most4 : U32) (cap : Host.payload_max4 mem s.host (core.num.U32.from_be_bytes da) = ok most4)
    (oversize : rq.payload > most4) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s rq = ok (.Never .TooLarge) := by
  have neverNotNow (why : fictionet_interface_datagrams.SendRefusal)
      (same : (ok (.Never why) : Result (fictionet_core.layer.Sending
        (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)) =
        ok (.Now hd)) : False := by
    rw [Result.ok.injEq] at same
    cases same
  let headerAfter (payload : U32) (next : Result (Option fictionet_core.addresses.Address)) :
      Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal) := do
    let hop ← next
    match hop with
    | none => ok (.Never .NoRoute)
    | some next_hop =>
      if payload > most4 then ok (.Never .TooLarge)
      else do
        let len ← fictionet_interface_datagrams.length v4.HEADER
        let bytes ← len + payload
        ok (.Now ⟨v4.HEADER, ⟨next_hop, bytes, rq.tos⟩, 0#usize⟩)
  have refuseAfterRoute (next : Result (Option fictionet_core.addresses.Address))
      (previous : headerAfter probe next = ok (.Now hd)) :
      headerAfter rq.payload next = ok (.Never .TooLarge) := by
    unfold headerAfter at previous ⊢
    obtain ⟨hop, read, accepted⟩ := bind_eq_ok_elim previous
    cases hop with
    | none => exact (neverNotNow _ accepted).elim
    | some _ => simp only [read, bind_ok, oversize, ↓reduceIte]
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at route ⊢
  rw [header_for_v4_run mem s s.host.config rq sa da rfl hsrc hdst most4 cap]
  rw [header_for_v4_run mem s s.host.config { rq with payload := probe } sa da rfl hsrc hdst most4 cap] at route
  dsimp only at route ⊢
  by_cases zeroTtl : rq.hop_limit.getD s.host.config.hop_limit = 0#u8
  · simp only [zeroTtl, ↓reduceIte] at route
    exact (neverNotNow _ route).elim
  simp only [zeroTtl, ↓reduceIte] at route ⊢
  obtain ⟨first, shifted, _⟩ := bind_eq_ok_elim route
  rw [shifted, bind_ok] at route ⊢
  by_cases zeroSource : first = 0#u32
  · simp only [zeroSource, ↓reduceIte] at route ⊢
    by_cases init : (rq.initializing && decide (rq.protocol = UDP) &&
        decide (core.num.U32.from_be_bytes sa = 0#u32) &&
        decide (core.num.U32.from_be_bytes da = core.num.U32.MAX)) = true
    · simp only [init, ↓reduceIte] at route ⊢
      obtain ⟨first, shifted, _⟩ := bind_eq_ok_elim route
      rw [shifted, bind_ok] at route ⊢
      by_cases invalid : (decide (first = 0#u32) || decide (first = 127#u32)) = true
      · simp only [invalid, ↓reduceIte] at route
        exact (neverNotNow _ route).elim
      · simp only [invalid] at route ⊢
        exact refuseAfterRoute _ route
    · simp only [init] at route
      exact (neverNotNow _ route).elim
  · simp only [zeroSource, ↓reduceIte] at route ⊢
    obtain ⟨assigned, checked, _⟩ := bind_eq_ok_elim route
    rw [checked, bind_ok] at route ⊢
    cases assigned
    · simp only [Bool.false_eq_true, ↓reduceIte] at route ⊢
      obtain ⟨anyIp, ours, _⟩ := bind_eq_ok_elim route
      rw [ours, bind_ok] at route ⊢
      cases anyIp
      · simp only [Bool.false_eq_true, ↓reduceIte] at route
        exact (neverNotNow _ route).elim
      · simp only [↓reduceIte] at route ⊢
        exact header_any_ip4_oversize mem s.host rq _ probe hd route most4 cap oversize
    · simp only [↓reduceIte] at route ⊢
      obtain ⟨first, shifted, _⟩ := bind_eq_ok_elim route
      rw [shifted, bind_ok] at route ⊢
      by_cases invalid : (decide (first = 0#u32) || decide (first = 127#u32)) = true
      · simp only [invalid, ↓reduceIte] at route
        exact (neverNotNow _ route).elim
      · simp only [invalid] at route ⊢
        exact refuseAfterRoute _ route

theorem header_spec_v4 {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (da : Std.Array U8 4#usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (hdst_eq : rq.destination = .V4 da) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  unfold HeaderSpecProp Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hpmax := hinv.pmax
  have huniq_cur : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl q.sent4 :=
    id_unique_of_atomic _ (hostOf_mdl_pos c e4 e6 g4 g6) q.sent4 hinv.sent4Atomic
  have mkNever4Arg : ∀ (hbad : ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0
      (sendOf rq (List.replicate rq.payload.val 0)) dg) (t : Nat),
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused .arguments] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none := by
    intro hbad t
    refine ⟨.send4 t 0 (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .arguments),
      ⟨(by intro h; cases h), q.paths, ⟨rfl, fun ⟨_, dg, _, hs, _⟩ => hbad ⟨dg, hs.1⟩⟩, rfl,
        Or.inl ⟨rfl, hbad⟩, by simpa using huniq_cur, by cases q; simp⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  cases hsrc_eq : rq.source with
  | V6 sa =>
    have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
      unfold Host.header_for; simp [hdst_eq, hsrc_eq]
    refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
    intro f hf; injection hf with hf; subst hf
    exact mkNever4Arg (fun ⟨_, hb⟩ => by
      have hlen := hb.2.1
      change (addrOf rq.source).length = 4 at hlen
      rw [hsrc_eq] at hlen
      change (wire sa.val).length = 4 at hlen
      rw [wire_length] at hlen
      have hsl : sa.val.length = 16 := by simp
      omega)
  | V4 sa =>
    set src32 := core.num.U32.from_be_bytes sa
    set dst32 := core.num.U32.from_be_bytes da
    let ttl : U8 := rq.hop_limit.getD c.hop_limit
    have httl_cases : (rq.hop_limit = none ∧ ttl = c.hop_limit) ∨ rq.hop_limit = some ttl := by
      cases hhl : rq.hop_limit with
      | none => left; exact ⟨rfl, by simp [ttl, hhl]⟩
      | some h => right; simp [ttl, hhl]
    obtain ⟨most4, cap, most4Value⟩ := IpLayerPmtu.payload_max4_native mem s.host dst32
    have hmost4_link : most4.val ≤ c.mtu.val - 20 := by
      rw [most4Value, hpmax.1]
      split
      · exact min_le_left _ _
      · exact Nat.le_refl _
    have cacheLimit : q.pmtu4.limit c.mtu.val dst32.bv = most4.val + 20 := by
      rw [hinv.pmtu4.1, IpLayerPmtu.ipv4CacheOf_limit, most4Value, hpmax.1]
      split
      · rename_i live
        have member : IpLayerPmtu.pathSlot4 s.host dst32 ∈ s.host.pmtu4.val := by
          unfold IpLayerPmtu.pathSlot4
          exact List.getElem_mem _
        have floor := hinv.pmtu4.2 _ member live.1
        omega
      · omega
    have currentLimit (pay : List UInt8) :
        Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq pay) = most4.val + 20 := by
      unfold Whole.sendLimit4
      simp only [hostOf, RfcFormIpReading.ipHostOf, Bool.false_eq_true, ↓reduceIte,
        HostPaths.sendLimit, discovers, sendKey, sendOf, RfcFormIpReading.ipSendOf,
        hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire]
      rw [← u32_from_be_bytes_wire da, addr4_natBytes]
      exact cacheLimit
    let boot4 : Bool := rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
      decide (dst32 = core.num.U32.MAX)
    have hhf_v4 := header_for_v4_run mem s c rq sa da hcfg hsrc_eq hdst_eq most4 cap
    dsimp only at hhf_v4
    simp only [show rq.hop_limit.getD c.hop_limit = ttl from rfl,
      show core.num.U32.from_be_bytes sa = src32 from rfl,
      show core.num.U32.from_be_bytes da = dst32 from rfl,
      show (rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
        decide (dst32 = core.num.U32.MAX)) = boot4 from rfl] at hhf_v4
    by_cases httl0 : ttl = 0#u8
    · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
        rw [hhf_v4]; simp only [httl0, ↓reduceIte]
      refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
      intro f hf; injection hf with hf; subst hf
      exact mkNever4Arg (fun ⟨dg, hb⟩ => by
        have httl_v : dg.header.ttl.toNat = 0 := by
          have h1 : dg.header.ttl.toNat =
              (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl := by
            simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.2.2.2.2.2.2.2.1
          have h2 : (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl = ttl.val := by
            rcases httl_cases with ⟨hnone, hteq⟩ | hsome
            · rw [hnone, hteq]; rfl
            · rw [hsome]; rfl
          rw [h1, h2, httl0]; rfl
        exact hb.may_send.1 httl_v)
    · have httl_nz : ttl.val ≠ 0 := fun e => httl0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show dst32 >>> 24#i32 ⦃ r => r.val = dst32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      have hholds4 : Host.holds4 mem s.host src32 = ok (e4.any (fun e => e.address == src32)) := by
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (holds4_spec mem s.host s4 hs4 hs4le src32)
        rw [hs4eq] at hrv; rw [hr, hrv]
        congr 1; apply List.any_congr rfl; intro e; by_cases h : e.address = src32 <;> simp [h]
      -- Helper for the common post-source-check IPv4 body (given `hop_eval` matching `hop4For`)
      have hbody4 :
          ∀ (hopAct : Result (Option fictionet_core.addresses.Address)),
          ((src32.val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧ rq.protocol.val = 17 ∧
              src32.val = 0 ∧ dst32.val = 4294967295) ∨
           (src32.val / 2 ^ 24 ≠ 0 ∧ e4.any (fun e => e.address == src32) = true)) →
          hopAct = ok ((hop4For c e4 (redirOf s.host) src32 dst32 rq.tos).map
            (fun y => .V4 (core.num.U32.to_be_bytes y))) →
          ∃ o : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
              fictionet_interface_datagrams.SendRefusal,
            (do
              let i1 ← dst32 >>> 24#i32
              if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
              else do
                let hop ← hopAct
                match hop with
                | none => ok (.Never .NoRoute)
                | some next_hop =>
                  if rq.payload > most4 then ok (.Never .TooLarge)
                  else do
                    let i2 ← fictionet_interface_datagrams.length v4.HEADER
                    let i3 ← i2 + rq.payload
                    ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)) = ok o ∧
            (∀ hd, o = .Now hd →
              hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧
              hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
              (∀ (now : U64) (t : Nat) (out : Slice U8),
                out.length = hd.len.val + rq.payload.val →
                ∃ s' out' e q',
                  Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out = ok (s', out') ∧
                  out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
                  Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t ∧
                  s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
                  s'.host.icmp.count = s.host.icmp.count ∧
                  s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧
                  IpInv mem c e4 e6 g4 g6 s' q') ∧
              (∀ (t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
                ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e =
                  [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none)) ∧
            (o = .Later → ∀ (now : U64) s',
              Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s' →
              (s'.host.want_wake = 0#u64 ∨
                (s'.host.want_wake ≠ core.num.U64.MAX ∧ max (min now.val (U64.max - 1)) s.host.now.val < s'.host.want_wake.val)) ∧
              ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w ∧
                w.val ≠ U64.max) ∧
            (∀ f, o = .Never f → ∀ t : Nat,
              ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none) := by
        intro hopAct hsrc_ok hhopAct
        by_cases hdst0 : dst32.val / 2 ^ 24 = 0
        · have heq0 : d24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst0]; rfl)
          refine ⟨.Never .Arguments, by rw [hd24]; simp only [bind_ok, heq0, decide_true, Bool.true_or, ↓reduceIte],
            (fun _ h => by cases h), (fun h => by cases h), ?_⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun ⟨dg, hb⟩ => by
            have hdg_dst : dg.header.dst.toNat = dst32.val := by
              have h1 : dg.header.dst = addr4 (wire da.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.2.2.2.2.1
              rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            have hntn := hb.destination_not_this_network
            unfold v4IsThisNetwork at hntn
            rw [hdg_dst] at hntn; exact hntn (by omega))
        · have hne0 : d24 ≠ 0#u32 := by intro h; exact hdst0 (by rw [← hd24v, h]; rfl)
          -- RFC 1122 3.2.1.3(g): unconditional `127/8` destination refusal
          by_cases hdst_lb : dst32.val / 2 ^ 24 = 127
          · have heq127 : d24 = 127#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst_lb]; rfl)
            have h1270 : ¬ (127#u32 = 0#u32) := by decide
            refine ⟨.Never .Arguments, by
                rw [hd24]; simp only [bind_ok, heq127, h1270, decide_false, decide_true,
                  Bool.false_or, ↓reduceIte],
              (fun _ h => by cases h), (fun h => by cases h), ?_⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever4Arg (fun ⟨dg, hb⟩ => by
              have hdg_dst : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.2.2.2.2.1
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              have hnlb := hb.destination_not_loopback
              unfold v4IsLoopback at hnlb
              rw [hdg_dst] at hnlb; exact hnlb (by omega))
          have hdst_nlb : dst32.val / 2 ^ 24 ≠ 127 := hdst_lb
          have hne127 : d24 ≠ 127#u32 := by intro h; exact hdst_nlb (by rw [← hd24v, h]; rfl)
          have hfh4 := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
            src32 dst32 rq.tos
          cases hhop_case : hop4For c e4 (redirOf s.host) src32 dst32 rq.tos with
          | none =>
            rw [hhop_case] at hhopAct hfh4
            simp only [Option.map_none] at hhopAct
            refine ⟨.Never .NoRoute, by
              rw [hd24]; simp only [bind_ok, hne0, hne127, decide_false, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte]; rw [hhopAct]; simp only [bind_ok],
              (fun _ h => by cases h), (fun h => by cases h), ?_⟩
            intro f hf t; injection hf with hf; subst hf
            have hno : ¬ ∃ nh, FirstHop (hostOf c e4 e6 g4 g6) q.paths
                (sendKey (sendOf rq (List.replicate rq.payload.val 0))) nh := by
              simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire] using hfh4
            refine ⟨.send4 t t (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .noRoute),
              ⟨(by intro h; cases h), q.paths, ⟨rfl, fun ⟨nh, _, _, hs, _⟩ =>
                hno ⟨nh, hs.2.1⟩⟩, rfl,
                Or.inr (Or.inl ⟨rfl, hno⟩), by simpa using huniq_cur, by cases q; simp⟩,
              rfl, rfl, rfl, rfl, rfl⟩
          | some nh =>
            rw [hhop_case] at hhopAct hfh4
            simp only [Option.map_some] at hhopAct
            obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh4
            by_cases hbig : rq.payload > most4
            · have hgt : most4.val < rq.payload.val := by scalar_tac
              refine ⟨.Never .TooLarge, by
                rw [hd24]; simp only [bind_ok, hne0, hne127, decide_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte]; rw [hhopAct]; simp only [bind_ok, hbig, ↓reduceIte],
                (fun _ h => by cases h), (fun h => by cases h), ?_⟩
              intro f hf t; injection hf with hf; subst hf
              have hfh_key : FirstHop (hostOf c e4 e6 g4 g6) q.paths
                  (sendKey (sendOf rq (List.replicate rq.payload.val 0))) (natBytes 4 nh.val) := by
                simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                  RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire] using hfh_nh
              have hno_fit : ¬ ∃ nh' dg' st'',
                  Ipv4Sendable (hostOf c e4 e6 g4 g6) q.paths 0 (sendOf rq (List.replicate rq.payload.val 0))
                    nh' dg' st'' ∧
                  dg'.header.totalLength.toNat ≤ Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4
                    (sendOf rq (List.replicate rq.payload.val 0)) := by
                rintro ⟨_, dg', _, ⟨hbd', _⟩, hfit⟩
                rw [currentLimit] at hfit
                obtain ⟨b, henc'⟩ := hbd'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hpay' := hbd'.2.2.2.2.2.2.2.2.2.2.2.1
                have hlen_ge : 20 + dg'.payload.length ≤ dg'.header.totalLength.toNat := by
                  have hmd := henc'.2.2.2.2
                  unfold ipv4Meaning at hmd
                  dsimp only at hmd
                  split at hmd
                  · rename_i hcond
                    split at hmd
                    · cases hmd
                      have hbl : v4TotalLength b < 65536 := by
                        unfold v4TotalLength be16
                        have := IpLayerWire.beNat_lt b 2 2; omega
                      have hpl : (slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b)).length ≤
                          v4TotalLength b - v4HeaderLen b := by simp [slice]
                      have hhl : 20 ≤ v4HeaderLen b := by unfold v4HeaderLen; omega
                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]
                      omega
                    · cases hmd
                  · cases hmd
                have hpay_len : dg'.payload.length = rq.payload.val := by
                  dsimp only [sendOf, RfcFormIpReading.ipSendOf] at hpay'; rw [hpay', List.length_replicate]
                omega
              have hbuilt_disj :
                  (∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq (List.replicate rq.payload.val 0)) dg) ∨
                  (20 + (sendOf rq (List.replicate rq.payload.val 0)).payload.length > 65535 ∧
                    ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0
                      { sendOf rq (List.replicate rq.payload.val 0) with payload := [] } dg) := by
                by_cases h65 : rq.payload.val ≤ 65515
                · left
                  have hbuf_max : 20 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
                    rw [List.length_replicate]
                    have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
                    change 65535 ≤ Usize.max at h65u
                    omega
                  let buf := mkBuf 20 (List.replicate rq.payload.val 0) hbuf_max
                  obtain ⟨_, dg, _, _, _, _, _, _, _, hbuilt_buf⟩ :=
                    ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                      (by rw [mkBuf_length, List.length_replicate]; omega)
                      (by rw [mkBuf_length, List.length_replicate]; omega)
                      httl_nz hsrc_ok hdst0 hdst_nlb
                  have hdrop_buf : wire (buf.val.drop 20) = List.replicate rq.payload.val 0 := by
                    rw [wire_drop]; exact mkBuf_drop 20 _ _
                  rw [hdrop_buf] at hbuilt_buf
                  exact ⟨dg, hbuilt_buf⟩
                · right
                  have hgt65 : 20 + (sendOf rq (List.replicate rq.payload.val 0)).payload.length > 65535 := by
                    change 20 + (List.replicate rq.payload.val (0 : UInt8)).length > 65535
                    rw [List.length_replicate]; omega
                  refine ⟨hgt65, ?_⟩
                  have hbuf_max : 20 + ([] : List UInt8).length ≤ Usize.max := by
                    have h20u : (20#usize : Usize).val ≤ Usize.max := by scalar_tac
                    change 20 ≤ Usize.max at h20u
                    simpa using h20u
                  let buf := mkBuf 20 [] hbuf_max
                  obtain ⟨_, dg, _, _, _, _, _, _, _, hbuilt_buf⟩ :=
                    ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                      (by rw [mkBuf_length]; simp)
                      (by rw [mkBuf_length]; simp)
                      httl_nz hsrc_ok hdst0 hdst_nlb
                  have hdrop_buf : wire (buf.val.drop 20) = [] := by
                    rw [wire_drop]; exact mkBuf_drop 20 [] hbuf_max
                  rw [hdrop_buf] at hbuilt_buf
                  exact ⟨dg, hbuilt_buf⟩
              refine ⟨.send4 t 0 (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .tooLarge),
                ⟨(by intro h; cases h), q.paths, ⟨rfl, hno_fit⟩, rfl,
                  Or.inr (Or.inr ⟨rfl, hbuilt_disj, ⟨natBytes 4 nh.val, hfh_key⟩⟩),
                  by simpa using huniq_cur, by cases q; simp⟩,
                rfl, rfl, rfl, rfl, rfl⟩
            · have hle_pay : rq.payload.val ≤ c.mtu.val - 20 := by
                have : rq.payload.val ≤ most4.val := by scalar_tac
                omega
              have hhdr4 : v4.HEADER = 20#usize := by
                unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
              obtain ⟨hlu, hluv⟩ := length_u32_ok 20#usize (by scalar_tac)
              let bytes4 : U32 := UScalar.ofNat (20 + rq.payload.val) (by change 20 + rq.payload.val ≤ 4294967295; omega)
              have hadd : (UScalar.cast .U32 20#usize : U32) + rq.payload = ok bytes4 := by
                have h : (UScalar.cast .U32 20#usize : U32) + rq.payload ⦃ x => x.val = 20 + rq.payload.val ⦄ := by
                  step as ⟨x, hx⟩; rw [hx, hluv]; rfl
                obtain ⟨x, hx, hxv⟩ := ok_of_spec h
                rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
              let hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
                ⟨20#usize, ⟨.V4 (core.num.U32.to_be_bytes nh), bytes4, rq.tos⟩, 0#usize⟩
              have hres : (do
                  let i1 ← dst32 >>> 24#i32
                  if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
                  else do
                    let hop ← hopAct
                    match hop with
                    | none => ok (.Never .NoRoute)
                    | some next_hop =>
                      if rq.payload > most4 then ok (.Never .TooLarge)
                      else do
                        let i2 ← fictionet_interface_datagrams.length v4.HEADER
                        let i3 ← i2 + rq.payload
                        ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)) =
                  (ok (.Now hd) : Result (fictionet_core.layer.Sending
                    (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)) := by
                rw [hd24]; simp only [hne0, hne127, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                  bind_ok]
                rw [hhopAct]; simp only [bind_ok, hbig, ↓reduceIte, hhdr4, hlu, hadd, hd]
              refine ⟨.Now hd, hres, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩
              intro hd' heq; injection heq with heq; subst heq
              refine ⟨by simp [hd]; omega, rfl, by simp [hd, bytes4], ?_, ?_⟩
              · intro now t out hout_len
                have hout_val : out.length = 20 + rq.payload.val := by simpa [hd] using hout_len
                have h20 : 20 ≤ out.length := by omega
                have hle_mtu : out.length ≤ c.mtu.val := by omega
                obtain ⟨out', dg, hw, hlen', hdrop', henc, htot, htos, hdg_at, hbuilt⟩ :=
                  ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da out 0
                    hsrc_eq hdst_eq h20 (by omega) httl_nz hsrc_ok hdst0 hdst_nlb
                obtain ⟨host_new, hwrap, hhost_r4, hhost_r6, hcfg', hpmax', hpmtu', hlinkMtu', hpmtu4', hacquiring', hv4', hv4l',
                  hv6', hv6l', hg4', hg4l', hg6', hg6l', hl6', hicmp', hlim', hlim4', hnow_ge,
                  hlast4', hlast4Redir', hredir_case⟩ :=
                  wrap4_no_routes mem c e4 e6 g4 g6 s q rq sa da now out out' hinv
                    hsrc_eq hdst_eq hsrc_ok hdst0 hw
                -- Choose `paths_fin` matching `redirOf host_new` (keeping or evicting redirect)!
                obtain ⟨paths_fin, hcache_fin, hpaths_fin, howedOk_fin⟩ :
                    ∃ paths_fin,
                      CacheAfterSend (hostOf c e4 e6 g4 g6) q.paths
                        ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩
                        (natBytes 4 nh.val) paths_fin ∧
                      PathsInv c (redirOf host_new) paths_fin ∧
                      ∀ f ∈ q.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf host_new) f := by
                  rcases hredir_case with hsame | ⟨rs, rd, rt, rg, hred_was, hred_now, hqnil, hne_r⟩
                  · exact ⟨paths', hcache', by rw [hsame]; exact hpaths',
                      fun f hf => by rw [hsame]; exact hinv.owedOk f hf⟩
                  · have hp_was : PathsInv c (some (rs, rd, rt, rg)) q.paths := by
                      rw [← hred_was]; exact hinv.paths
                    have hhop_was : hop4For c e4 (some (rs, rd, rt, rg)) src32 dst32 rq.tos = some nh := by
                      rw [← hred_was]; exact hhop_case
                    obtain ⟨_, paths_e, hcache_e, hpaths_e⟩ :=
                      firstHop4_of_hop4For_evict c e4 e6 g4 g6 rs rd rt rg q.paths hp_was
                        src32 dst32 rq.tos hne_r nh hhop_was
                    exact ⟨paths_e, hcache_e, by rw [hred_now]; exact hpaths_e,
                      fun f hf => by rw [hqnil] at hf; cases hf⟩
                let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb := { s with host := host_new }
                let fr : StackBoundary.Frame :=
                  ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
                have hnh_eq : addrOf hd.requested.next_hop = natBytes 4 nh.val := by
                  simp [hd, addrOf, u32_to_be_bytes_wire]
                have hkey_eq : sendKey (sendOf rq (wire (out.val.drop 20))) =
                    ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
                have hsendable : Ipv4Sendable (hostOf c e4 e6 g4 g6) q.paths 0
                    (sendOf rq (wire (out.val.drop 20))) (natBytes 4 nh.val) dg paths_fin :=
                  ⟨hbuilt, hkey_eq ▸ hfh_nh, hkey_eq ▸ hcache_fin, fun h => by simp [hostOf, RfcFormIpReading.ipHostOf] at h⟩
                have hfit : dg.header.totalLength.toNat ≤
                    Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq (wire (out.val.drop 20))) := by
                  rw [currentLimit, htot, hout_val]
                  have payloadFits : rq.payload.val ≤ most4.val := by scalar_tac
                  omega
                have huniq' : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl (q.sent4 ++ [(t, dg)]) :=
                  id_unique_append_atomic _ t (hostOf_mdl_pos c e4 e6 g4 g6) q.sent4 dg hinv.sent4Atomic hdg_at
                let q' : Whole.State := { q with paths := paths_fin, sent4 := q.sent4 ++ [(t, dg)] }
                have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                    (.send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent) q' := by
                  refine ⟨(by intro h; cases h), paths_fin, ⟨dg, hsendable, Or.inl ⟨hfit, rfl⟩⟩,
                    ⟨rfl, by simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
                             exact ⟨hnh_eq, henc, by simp [fr, hostOf, RfcFormIpReading.ipHostOf, hlen', hle_mtu],
                               by simp [fr, hd, htos]⟩⟩,
                    rfl, huniq', rfl⟩
                have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
                  { memLaws := hinv.memLaws, cfgEq := hcfg'.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
                    pmax := by
                      simpa only [s', hpmax', IpLayerPmtu.hostMtu6, hlinkMtu', hcfg',
                        q', Whole.State.cfg6, HostConfig.withLinkMtu6] using hinv.pmax,
                    addr4 := by
                      obtain ⟨s4', hs4', hle4', heq4'⟩ := hinv.addr4
                      exact ⟨s4', by simp only [s', hv4']; exact hs4',
                        by simp only [s', hv4l']; exact hle4', by simp only [s', hv4l']; exact heq4'⟩,
                    addr6 := by
                      obtain ⟨s6', hs6', hle6', heq6'⟩ := hinv.addr6
                      exact ⟨s6', by simp only [s', hv6']; exact hs6',
                        by simp only [s', hv6l']; exact hle6', by simp only [s', hv6l']; exact heq6'⟩,
                    groups4 := by simp only [s', hg4', hg4l']; exact hinv.groups4,
                    groups6 := by simp only [s', hg6', hg6l']; exact hinv.groups6,
                    last4 := hlast4', last4Redir := hlast4Redir',
                    last6 := by simp only [s', hl6']; exact hinv.last6,
                    reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
                    owed := by simp only [s', hicmp']; exact hinv.owed,
                    icmpCountHalf := by simp only [s', hicmp']; exact hinv.icmpCountHalf,
                    icmpSize := by simp only [s', hicmp']; exact hinv.icmpSize,
                    owedOk := howedOk_fin,
                    limit := by simp only [s', hlim']; exact hinv.limit,
                    limit4 := by simp only [s', hlim4']; exact hinv.limit4,
                    limitNow := ⟨by simp only [s', hlim']; have := hinv.limitNow.1; omega,
                      by simp only [s']; have := hinv.limitNow.2; omega⟩,
                    paths := hpaths_fin,
                    sent4Atomic := fun p hp => by
                      simp only [q', List.mem_append, List.mem_singleton] at hp
                      rcases hp with hm | rfl
                      · exact hinv.sent4Atomic p hm
                      · exact hdg_at,
                   
                    heldNone := hinv.heldNone, holdNone := hinv.holdNone,
                    defaults := ⟨hinv.defaults.1, by simp only [s', hhost_r4]; exact hinv.defaults.2.1,
                      by simp only [s', hhost_r6]; exact hinv.defaults.2.2⟩,
                    frozen := hinv.frozen_of rfl rfl rfl (by simp only [s', hicmp']) rfl,
                    sound := hinv.sound, v4Live := hinv.v4Live,
                    pmtu := by
                      simp only [s', q', hpmtu']
                      exact ⟨hcache_fin.2.2.1.trans hinv.pmtu.1, hinv.pmtu.2⟩,
                    pmtu4 := by
                      simpa only [s', q', hpmtu4'] using hinv.pmtu4
                    acquiring4 := by simpa only [s', q', hacquiring'] using hinv.acquiring4 }
                exact ⟨s', out', .send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent,
                  q', hwrap, hlen', hdrop', hstep, rfl, rfl, rfl, rfl, rfl, hnow_ge, by simp [s', hicmp'], rfl, rfl, hinv'⟩
              · have hbuf_max : 20 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
                  rw [List.length_replicate]
                  have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
                  change 65535 ≤ Usize.max at h65u
                  omega
                let buf := mkBuf 20 (List.replicate rq.payload.val 0) hbuf_max
                obtain ⟨_, dg, _, _, _, _, htot, _, _, hbuilt_buf⟩ :=
                  ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                    (by rw [mkBuf_length, List.length_replicate]; omega)
                    (by rw [mkBuf_length, List.length_replicate]; omega)
                    httl_nz hsrc_ok hdst0 hdst_nlb
                have hdrop_buf : wire (buf.val.drop 20) = List.replicate rq.payload.val 0 := by
                  rw [wire_drop]; exact mkBuf_drop 20 _ _
                rw [hdrop_buf] at hbuilt_buf
                have hnh_eq : addrOf hd.requested.next_hop = natBytes 4 nh.val := by
                  simp [hd, addrOf, u32_to_be_bytes_wire]
                have hkey_eq : sendKey (sendOf rq (List.replicate rq.payload.val 0)) =
                    ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
                have hby_eq : hd.requested.bytes.val = dg.header.totalLength.toNat := by
                  rw [htot, mkBuf_length, List.length_replicate]
                  simp [hd, bytes4]
                intro t why
                refine ⟨.send4Unsent t 0 (sendOf rq (List.replicate rq.payload.val 0))
                    (sendRefusalOf why) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
                  ⟨rfl, rfl, by rw [hnh_eq, hkey_eq]; exact hfh_nh,
                    ⟨dg, hbuilt_buf, hby_eq, rfl⟩, rfl⟩,
                  rfl, rfl, rfl, rfl, rfl⟩
      -- Dispatch on `src32 / 2^24 = 0` vs `≠ 0`:
      have hnh4_spec : Host.next_hop4_for mem s.host src32 dst32 rq.tos =
          ok ((hop4For c e4 (redirOf s.host) src32 dst32 rq.tos).map
            (fun y => .V4 (core.num.U32.to_be_bytes y))) := by
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 src32 dst32 rq.tos)
        rw [hcfg, hs4eq] at hrv; rw [hr, hrv]
      by_cases hs0 : src32.val / 2 ^ 24 = 0
      · have heq0 : s24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hs24v, hs0]; rfl)
        by_cases hinit : boot4 = true
        · have hboot : rq.initializing = true ∧ rq.protocol.val = 17 ∧
              src32.val = 0 ∧ dst32.val = 4294967295 := by
            simp only [boot4, Bool.and_eq_true, decide_eq_true_eq] at hinit
            obtain ⟨⟨⟨hi, hp⟩, hs⟩, hd⟩ := hinit
            refine ⟨hi, by rw [hp]; unfold UDP; rfl, by rw [hs]; rfl, by rw [hd]; rfl⟩
          obtain ⟨o, ho, hrest⟩ := hbody4 _ (Or.inl ⟨hs0, hboot⟩) hnh4_spec
          refine ⟨o, ?_, hrest⟩
          rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, heq0, hinit]; exact ho
        · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
            rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, heq0, hinit, Bool.false_eq_true]
          refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun ⟨dg, hb⟩ => by
            have hdg_src : dg.header.src.toNat = src32.val := by
              have h1 : dg.header.src = addr4 (wire sa.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.2.2.2.1
              rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            have htn : v4IsThisNetwork dg.header.src := by unfold v4IsThisNetwork; rw [hdg_src]; omega
            rcases hb.may_send.2.1 with ⟨_, hnt, _⟩ | ⟨hi, hs00, hlb, hp17⟩
            · exact hnt htn
            · have hdg_dst : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf,
                    ipWire_eq_wire] using hb.2.2.2.2.1
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              have hproto : dg.header.protocol.toNat = rq.protocol.val := by
                simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.2.2.2.2.2.1
              unfold v4IsLimitedBroadcast at hlb
              apply hinit
              simp only [boot4, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨hi, ?_⟩, ?_⟩, ?_⟩
              · unfold UDP; exact UScalar.eq_of_val_eq (by rw [← hproto, hp17]; rfl)
              · exact UScalar.eq_of_val_eq (by rw [← hdg_src, hs00]; rfl)
              · exact UScalar.eq_of_val_eq (by rw [← hdg_dst, hlb]; rfl))
      · have hne0 : s24 ≠ 0#u32 := by intro h; exact hs0 (by rw [← hs24v, h]; rfl)
        by_cases hheld : e4.any (fun e => e.address == src32) = true
        · have hcache_or_nh :
              (match s.host.last4.2 with
               | none => Host.next_hop4_for mem s.host src32 dst32 rq.tos
               | some nh =>
                 if s.host.last4.1 = dst32 then do
                   let a ← fictionet_core.addresses.Address.v4 nh
                   ok (some a)
                 else Host.next_hop4_for mem s.host src32 dst32 rq.tos) =
              ok ((hop4For c e4 (redirOf s.host) src32 dst32 rq.tos).map
                (fun y => .V4 (core.num.U32.to_be_bytes y))) := by
            rcases hl4 : s.host.last4 with ⟨ld, lo⟩
            cases lo with
            | none => exact hnh4_spec
            | some nh0 =>
              dsimp only
              by_cases hhit : ld = dst32
              · subst hhit
                obtain ⟨hred_f, hhop_eq⟩ := hinv.last4 dst32 nh0 hl4
                have hheld_dec : e4.any (fun e => decide (e.address = src32)) = true := by
                  simpa [beq_iff_eq] using hheld
                have hred_none : redirOf s.host = none := by simp [redirOf, hred_f]
                rw [hred_none, hhop_eq src32 rq.tos hs0 hheld_dec]
                simp only [↓reduceIte, (addrOf_v4 nh0).1, bind_ok, Option.map_some]
              · simp only [hhit, ↓reduceIte]; exact hnh4_spec
          obtain ⟨o, ho, hrest⟩ := hbody4 _ (Or.inr ⟨hs0, hheld⟩) hcache_or_nh
          refine ⟨o, ?_, hrest⟩
          rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, hne0, hholds4, hheld]; exact ho
        · have hheld_f : e4.any (fun e => e.address == src32) = false :=
            Bool.eq_false_iff.mpr hheld
          have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
            rw [hhf_v4]
            simp only [httl0, ↓reduceIte, hs24, bind_ok, hne0, hholds4, hheld_f, Bool.false_eq_true,
              IpLayerAnyIpOff.any_ip_ours4_off mem s.host src32 (by rw [hcfg]; exact hinv.defaults.1)]
          refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun ⟨dg, hb⟩ => by
            have hdg_src : dg.header.src.toNat = src32.val := by
              have h1 : dg.header.src = addr4 (wire sa.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.2.2.2.1
              rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            rcases hb.may_send.2.1 with ⟨hown, _⟩ | ⟨_, hs00, _⟩
            · simp only [hostAddresses, hostOf_local4, hdg_src, List.any_eq_true, beq_iff_eq] at hown
              obtain ⟨e, he, heq⟩ := hown
              have hval_eq := natBytes4_inj src32.val e.address.val (u32_lt _) (u32_lt _) heq
              apply hheld
              simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨e, he, UScalar.eq_of_val_eq hval_eq.symm⟩
            · rw [hdg_src] at hs00; omega)

theorem ipv6_built_bytes_ge (cfg : HostConfig) (req : Send) (fr : StackBoundary.Frame)
    (hbf : Ipv6Built cfg req fr) :
    40 + req.payload.length ≤ fr.bytes.length := by
  obtain ⟨pk, off, henc', _, htail', _, _, _, _, _, _, hbody', _⟩ := hbf.2.2.2.2
  have hmean := henc'.2.2.1
  have hbl := henc'.2.1
  have hoff_ge : 40 ≤ off :=
    (ipv6_encodes_tail_props _ pk fr.bytes req.protocol off henc' htail').1
  have hbody_le : pk.body.length ≤ fr.bytes.length - off := by
    unfold ipv6Meaning at hmean
    have hcond : fr.bytes.length ≥ 40 ∧ fr.bytes.length ≥ 40 + v6PacketPayloadLength fr.bytes ∧
        v6Version fr.bytes = 6 := by
      by_contra hc; simp [hc] at hmean
    simp only [hcond, and_self, ↓reduceIte] at hmean
    cases hw' : (ipv6Walk (protocolConfig6 cfg) fr.bytes).result with
    | error e => simp [hw'] at hmean
    | ok t' =>
      simp only [hw', Option.some.injEq] at hmean
      have ht' : t' = .upper req.protocol off :=
        (congrArg Ipv6Packet.tail hmean).trans htail'
      subst ht'
      have hbeq : pk.body = slice fr.bytes off (40 + v6PacketPayloadLength fr.bytes - off) :=
        (congrArg Ipv6Packet.body hmean).symm
      rw [hbeq]; simp [slice, hbl]
  rw [hbody'] at hbody_le
  omega

end IpLayerSend
