import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Effect.PayloadMax6

/-! # The owed queue's path limits, read at a clock

`Host.settle_owed` reads each owed IPv6 message's path limit at `max now host.now`
(`path_payload6` over the learned buckets, `owed_cache6_spec`). Read at the clock the RFC
state's estimates were last aged to, that limit is the RFC one exactly (`owed_limit_at`); read
later, a learned estimate can only have expired, so the limit is at least the RFC one
(`path_payload6_mono`, `owed_limit_after`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A path payload limit read later is no smaller: an estimate that holds at the later clock
held at the earlier one. -/
theorem path_payload6_mono (entries : Slice Pmtu6) (link : U32) (destination : U128)
    {early late expiry : U64} (hle : early.val ≤ late.val) {r1 r2 : U32}
    (h1 : path_payload6 entries link destination early expiry = ok r1)
    (h2 : path_payload6 entries link destination late expiry = ok r2) :
    r1.val ≤ r2.val := by
  obtain ⟨a, ha, va⟩ := path_payload6_spec entries link destination early expiry
  obtain ⟨b, hb, vb⟩ := path_payload6_spec entries link destination late expiry
  rw [h1, Result.ok.injEq] at ha; rw [h2, Result.ok.injEq] at hb
  subst ha; subst hb
  by_cases hl : holds6Spec (slot entries.val (destination.val % entries.length)) late expiry
  · have he : holds6Spec (slot entries.val (destination.val % entries.length)) early expiry :=
      ⟨hl.1, by have := hl.2; omega⟩
    rw [va, vb, ite_eq_left he, ite_eq_left hl]
  · rw [vb, ite_eq_right hl, va]
    split <;> omega

/-- The bucket slice `Host.settle_owed` reads: the configured prefix when an IPv6 estimate is
learned, none otherwise. -/
def owedCount (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Usize :=
  if host.has_pmtu6 then host.path_mtu_entries.2 else 0#usize

end IpLayerPmtu

namespace IpLayerFrontFitting

open IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The limit `Host.settle_owed` reads for the IPv6 path to `d` at a clock `T` the RFC state's
estimates were aged to is the RFC limit of that path. -/
theorem owed_limit_at
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (pmtu : Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths) (pmax : PayloadMax c e4 e6 g4 g6 s q)
    (least : 68 ≤ c.mtu.val)
    (entries : Slice Pmtu6) (view : Pmtu6View mem s.host entries) (active : Slice Pmtu6)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := owedCount s.host } = ok active)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, path_payload6 active s.host.payload_max.2 d T s.host.config.path_mtu_expiry_ms.2 = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) := by
  obtain ⟨active', read', atNow, _⟩ := owed_cache6_spec mem { s.host with now := T } entries view
  have same : active' = active := by
    have h : (ok active' : Result (Slice Pmtu6)) = ok active := read'.symm.trans read
    rwa [Result.ok.injEq] at h
  subst same
  obtain ⟨r, hr, hrv⟩ := IpLayerSend.payload_max6_read mem c e4 e6 g4 g6 s q pmtu pmax least T aged d src tos
  exact ⟨r, (atNow d).trans hr, hrv⟩

/-- Read at a clock no earlier than the host's, the limit `Host.settle_owed` reads for the IPv6
path to `d` is at least the RFC limit of that path in the state of the rules. -/
theorem owed_limit_after
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (pmtu : Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths) (pmax : PayloadMax c e4 e6 g4 g6 s q)
    (least : 68 ≤ c.mtu.val) (agedLe : q.aged ≤ s.host.now.val)
    (entries : Slice Pmtu6) (view : Pmtu6View mem s.host entries) (active : Slice Pmtu6)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := owedCount s.host } = ok active)
    (T : U64) (after : s.host.now.val ≤ T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, path_payload6 active s.host.payload_max.2 d T s.host.config.path_mtu_expiry_ms.2 = ok r ∧
      min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40 := by
  have bound : q.aged < 2 ^ UScalarTy.U64.numBits :=
    Nat.lt_of_le_of_lt agedLe s.host.now.hBounds
  let early : U64 := U64.ofNatCore q.aged bound
  have early_val : early.val = q.aged := U64.ofNatCore_val_eq bound
  obtain ⟨r1, h1, v1⟩ := owed_limit_at mem c e4 e6 g4 g6 s q pmtu pmax least entries view active read early
    (fun _ => early_val.symm) d src tos
  obtain ⟨r2, h2, _⟩ := path_payload6_spec active s.host.payload_max.2 d T s.host.config.path_mtu_expiry_ms.2
  have mono := path_payload6_mono active s.host.payload_max.2 d
    (by rw [early_val]; exact Nat.le_trans agedLe after) h1 h2
  exact ⟨r2, h2, by omega⟩

end IpLayerFrontFitting
