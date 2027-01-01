import IpLayer.Lemmas.Host.StaticRouteSelection
import FictionetLayerIp.Groups.Host_set_now
import FictionetLayerIp.Groups.routes_earliest_expiry6_loop
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wrap
import FictionetLayerIp.Groups.wrap6
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Top.LaterClock

/-! Cache lifetime for host static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Updating the clock frames the route tables. The clock keeps the later of its time and the
call's. It invalidates each cached next hop at that cache's deadline, using the requested time for
the check. -/
theorem set_now_route_cache_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Host.set_now mem h now = ok
      { h with
        now := if callNow now > h.now then callNow now else h.now
        last4 := if h.last4_until ≤ now then (0#u32, none) else h.last4
        last4_until := if h.last4_until ≤ now then core.num.U64.MAX else h.last4_until
        last6 := if h.last6_until ≤ now then (0#u128, 0#u128, none) else h.last6
        last6_until := if h.last6_until ≤ now then core.num.U64.MAX else h.last6_until } := by
  unfold Host.set_now
  rw [call_time_eq, bind_ok]
  by_cases later : callNow now > h.now <;>
    by_cases due4 : h.last4_until ≤ now <;> by_cases due6 : h.last6_until ≤ now <;>
    simp only [later, due4, due6, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]

private structure ExpiryMinimum6 (rows : List routes.Route6) (now bound expiry : U64) : Prop where
  leBound : expiry.val ≤ bound.val
  leFuture : ∀ row ∈ rows, now.val < row.expires_at.val → expiry.val ≤ row.expires_at.val
  witnessed : expiry = bound ∨ ∃ row ∈ rows, now.val < row.expires_at.val ∧ expiry = row.expires_at

private theorem earliest_expiry6_loop_readback (table : Slice routes.Route6) (now : U64)
    (limit cursor : Usize) (tableBound : limit.val ≤ table.length) (bound : U64) :
    ∃ expiry, routes.earliest_expiry6_loop table now limit bound cursor = ok expiry ∧
      ExpiryMinimum6 ((table.val.take limit.val).drop cursor.val) now bound expiry := by
  rw [routes.earliest_expiry6_loop]
  by_cases inside : cursor < limit
  · have indexBound : cursor.val < table.length := by scalar_tac
    have prefixBound : cursor.val < (table.val.take limit.val).length := by
      rw [List.length_take]
      simp only [Slice.length] at tableBound
      scalar_tac
    have splitRows : (table.val.take limit.val).drop cursor.val =
        table.val[cursor.val] :: (table.val.take limit.val).drop (cursor.val + 1) := by
      rw [List.drop_eq_getElem_cons prefixBound, List.getElem_take]
    obtain ⟨row, read, rowVal⟩ := ok_of_spec (Slice.index_usize_spec table cursor indexBound)
    obtain ⟨next, increment, increased⟩ := ok_of_spec
      (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = cursor.val + 1 := increased
    rw [← rowVal, ← nextVal] at splitRows
    simp only [inside, ↓reduceIte, read, increment, bind_ok]
    rw [splitRows]
    by_cases lower : (decide (row.expires_at > now) && decide (row.expires_at < bound)) = true
    · simp only [lower, ↓reduceIte, bind_ok]
      obtain ⟨expiry, run, leStep, leTail, witness⟩ :=
        earliest_expiry6_loop_readback table now limit next tableBound row.expires_at
      have earlier := lower
      simp only [Bool.and_eq_true, decide_eq_true_eq] at earlier
      obtain ⟨future, smaller⟩ := earlier
      refine ⟨expiry, run, ⟨leStep.trans (Nat.le_of_lt smaller), ?_, ?_⟩⟩
      · intro candidate member after
        rcases List.mem_cons.mp member with same | tail
        · simpa only [same] using leStep
        · exact leTail candidate tail after
      · rcases witness with same | ⟨candidate, tail, after, value⟩
        · exact Or.inr ⟨row, List.mem_cons_self, future, same⟩
        · exact Or.inr ⟨candidate, List.mem_cons_of_mem _ tail, after, value⟩
    · simp only [lower, Bool.false_eq_true, ↓reduceIte, bind_ok]
      obtain ⟨expiry, run, leStep, leTail, witness⟩ :=
        earliest_expiry6_loop_readback table now limit next tableBound bound
      refine ⟨expiry, run, ⟨leStep, ?_, ?_⟩⟩
      · intro candidate member after
        rcases List.mem_cons.mp member with same | tail
        · subst candidate
          have leRow : bound.val ≤ row.expires_at.val := by
            by_contra late
            apply lower
            have earlier : row.expires_at < bound := Nat.lt_of_not_ge late
            have future : row.expires_at > now := after
            simp [earlier, future]
          exact leStep.trans leRow
        · exact leTail candidate tail after
      · rcases witness with same | ⟨candidate, tail, after, value⟩
        · exact Or.inl same
        · exact Or.inr ⟨candidate, List.mem_cons_of_mem _ tail, after, value⟩
  · have consumed : ((table.val.take limit.val).drop cursor.val) = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]
      scalar_tac
    simp only [inside, ↓reduceIte, consumed]
    exact ⟨bound, rfl, ⟨Nat.le_refl _, by simp, Or.inl rfl⟩⟩
termination_by limit.val - cursor.val
decreasing_by
  all_goals
    have earlier : cursor.val < limit.val := inside
    omega

/-- The native IPv6 cache deadline is the earliest future timestamp in
the live table prefix, with the maximum clock as the sentinel. Entries
that do not participate in route selection can shorten the cache life. -/
theorem earliest_expiry6_readback (table : Slice routes.Route6) (len : Usize) (now : U64) :
    ∃ expiry, routes.earliest_expiry6 table len now = ok expiry ∧
      (∀ row ∈ table.val.take len.val, now.val < row.expires_at.val → expiry.val ≤ row.expires_at.val) ∧
      (expiry = core.num.U64.MAX ∨
        ∃ row ∈ table.val.take len.val, now.val < row.expires_at.val ∧ expiry = row.expires_at) := by
  have fromLimit (limit : Usize) (bound : limit.val ≤ table.length)
      (sameRows : table.val.take limit.val = table.val.take len.val) :
      ∃ expiry, routes.earliest_expiry6_loop table now limit core.num.U64.MAX 0#usize = ok expiry ∧
        (∀ row ∈ table.val.take len.val, now.val < row.expires_at.val → expiry.val ≤ row.expires_at.val) ∧
        (expiry = core.num.U64.MAX ∨
          ∃ row ∈ table.val.take len.val, now.val < row.expires_at.val ∧ expiry = row.expires_at) := by
    obtain ⟨expiry, run, minimum⟩ :=
      earliest_expiry6_loop_readback table now limit 0#usize bound core.num.U64.MAX
    have zero : (0#usize : Usize).val = 0 := rfl
    refine ⟨expiry, run, ?_, ?_⟩
    · simpa only [zero, List.drop_zero, sameRows] using minimum.leFuture
    · simpa only [zero, List.drop_zero, sameRows] using minimum.witnessed
  unfold routes.earliest_expiry6
  by_cases shorter : len < Slice.len table
  · simp only [shorter, ↓reduceIte, bind_ok]
    exact fromLimit len (by scalar_tac) rfl
  · simp only [shorter, ↓reduceIte, bind_ok]
    have takeAll : table.val.length ≤ len.val := by scalar_tac
    exact fromLimit (Slice.len table) (Nat.le_refl _) (by
      change table.val.take table.val.length = _
      rw [List.take_length, List.take_of_length_le takeAll])

/-- Before the deadline every installed IPv6 row has the same expiry
status. Thus a cached longest-prefix choice remains an RFC choice
while the installed rows and connected configuration are unchanged. -/
theorem longestPrefixRoute6_before_deadline
    (rows : List routes.Route6) (dst : U128) (now later deadline : U64)
    (monotone : now.val ≤ later.val) (valid : later.val < deadline.val)
    (safe : ∀ row ∈ rows, now.val < row.expires_at.val → deadline.val ≤ row.expires_at.val)
    (gateway : Option (BitVec 128))
    (choice : LongestPrefixRoute6 (rows.map fun row =>
      ⟨row.«prefix».bv, row.prefix_len.val, row.gateway.bv, row.expires_at.val⟩) dst.bv now.val gateway) :
    LongestPrefixRoute6 (rows.map fun row =>
      ⟨row.«prefix».bv, row.prefix_len.val, row.gateway.bv, row.expires_at.val⟩) dst.bv later.val gateway := by
  have same (r : StaticRoute6) (member : r ∈ rows.map (fun row =>
      ⟨row.«prefix».bv, row.prefix_len.val, row.gateway.bv, row.expires_at.val⟩)) :
      routeMatches6 now.val dst.bv r ↔ routeMatches6 later.val dst.bv r := by
    obtain ⟨row, listed, rfl⟩ := List.mem_map.mp member
    unfold routeMatches6
    exact and_congr
      ⟨fun future => Nat.lt_of_lt_of_le valid (safe row listed future), Nat.lt_of_le_of_lt monotone⟩ Iff.rfl
  cases gateway with
  | none =>
    exact fun r member new => choice r member ((same r member).mpr new)
  | some gateway =>
    obtain ⟨r, member, matched, value, best⟩ := choice
    exact ⟨r, member, (same r member).mp matched, value, fun r' member' new =>
      best r' member' ((same r' member').mpr new)⟩

/-- A static IPv6 cache entry is refreshed on either address change or
when the installed table's expiry deadline is reached. -/
def refreshStaticRoute6 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (src dst : U128) : Prop :=
  h.last6.1 ≠ src ∨ h.last6.2.1 ≠ dst ∨ h.last6_until ≤ h.now

instance (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (src dst : U128) :
    Decidable (refreshStaticRoute6 h src dst) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Once IPv6 header write succeeds, native wrap either preserves the
cache or installs the checked next hop and exact route expiry. -/
theorem wrap6_static_route_cache_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok addresses)
    (addressBound : h.v6_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table)
    (routesEnabled : h.routes6_len > 0#usize)
    (tos protocol hops : U8) (s d : Array U8 16#usize) (out out' : Slice U8) (written : Bool)
    (writeOk : fictionet_proto_ip.ipv6.write out
      { traffic_class := tos, flow_label := 0#u32, next_header := protocol,
        hop_limit := hops, source := core.num.U128.from_be_bytes s,
        destination := core.num.U128.from_be_bytes d } = ok (written, out')) :
    let src := core.num.U128.from_be_bytes s
    let dst := core.num.U128.from_be_bytes d
    ∃ staticGateway : Option U128, ∃ hop deadline,
      LongestPrefixRoute6
        ((table.val.take h.routes6_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv h.now.val (staticGateway.map UScalar.bv) ∧
      hop = (if (addresses.val.take h.v6_len.val).any (fun c => decide (c.address = src))
        then hop6Of (staticGateway.getD h.config.gateway6) ⟨addresses.val.take h.v6_len.val, configuredCidrs h.six, duplicateCidrs h.six⟩ dst
        else none) ∧
      (∀ row ∈ table.val.take h.routes6_len.val, h.now.val < row.expires_at.val →
        deadline.val ≤ row.expires_at.val) ∧
      (deadline = core.num.U64.MAX ∨
        ∃ row ∈ table.val.take h.routes6_len.val,
          h.now.val < row.expires_at.val ∧ deadline = row.expires_at) ∧
      wrap6 mem h tos protocol hops s d out =
        ok ({ h with
                last6 := if refreshStaticRoute6 h src dst then (src, dst, hop) else h.last6
                last6_until := if refreshStaticRoute6 h src dst then deadline else h.last6_until }, out') := by
  dsimp only
  let src := core.num.U128.from_be_bytes s
  let dst := core.num.U128.from_be_bytes d
  obtain ⟨selected, longest, hopSpec⟩ :=
    next_hop6_v6_static_spec mem h addresses table readAddresses addressBound readTable src dst
  obtain ⟨hop, hopRun, hopEq⟩ := ok_of_spec hopSpec
  obtain ⟨deadline, expires, safe, witnessed⟩ := earliest_expiry6_readback table h.routes6_len h.now
  refine ⟨selected, hop, deadline, longest, hopEq, safe, witnessed, ?_⟩
  have used : h.routes6_len ≠ 0#usize := ne_of_gt routesEnabled
  generalize cache : h.last6 = cached
  rcases cached with ⟨cachedSrc, cachedDst, cachedHop⟩
  unfold wrap6 refreshStaticRoute6
  simp only [lift, bind_ok, cache, routesEnabled, readTable, expires, bne_iff_ne, ↓reduceIte, writeOk]
  have compare (a b : U128) : a.val = b.val ↔ a = b :=
    ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  by_cases sameSrc : cachedSrc = core.num.U128.from_be_bytes s <;>
    by_cases sameDst : cachedDst = core.num.U128.from_be_bytes d <;>
    by_cases due : h.last6_until ≤ h.now <;>
    simp [src, dst, sameSrc, sameDst, due, used, hopRun] <;>
    simp only [compare, sameSrc, sameDst, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]

#print axioms set_now_route_cache_eq
#print axioms earliest_expiry6_readback
#print axioms wrap6_static_route_cache_eq
#print axioms longestPrefixRoute6_before_deadline

end IpLayerHost

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem host_set_now_moves (ran : Host.set_now mem h now = ok h') : HostMoves now h h' := by
  unfold Host.set_now at ran
  obtain ⟨read, time, ran⟩ := Library.bind_ok_inv ran
  have le := call_time_le time
  obtain ⟨clock, pick, ran⟩ := Library.bind_ok_inv ran
  have value := IpLayerHost.later_clock_val pick
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran <;> cases Library.ok_inj ran
  · exact ⟨rfl, by simp only; omega, by simp only; omega, .inr ⟨rfl, rfl⟩, rfl, rfl, .inl rfl, .inl rfl⟩
  · exact ⟨rfl, by simp only; omega, by simp only; omega, .inl ⟨rfl, rfl⟩, rfl, rfl, .inl rfl, .inl rfl⟩

end IpLayerMoves
