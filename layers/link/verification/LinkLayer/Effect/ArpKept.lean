import LinkLayer.Inv.Ready
import LinkLayer.Inv.State.Memory
import LinkLayer.Effect.Owe
import LinkLayer.Effect.AskAt
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Advance

/-! # What a step that does not write the ARP table keeps

`ArpCacheUnchanged s s'`: `s'` keeps the ARP table of `s`, its used prefix
and its hint. `StepKept s s'` adds how the step moves the link's clock, and
that it leaves a ready link ready (`LinkReady`). The calls here give it, read
off their specs. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState LinkLayerReady

set_option autoImplicit false

namespace LinkLayerArp

/-- How a call moves the link's clock: never back, and never from below the largest `u64` to it. -/
structure ClockOn (before after : U64) : Prop where
  not_back : before.val ≤ after.val
  below_max : before.val < U64.max → after.val < U64.max

@[refl]
theorem ClockOn.refl (clock : U64) : ClockOn clock clock := ⟨Nat.le_refl _, id⟩

theorem ClockOn.trans {a b c : U64} (first : ClockOn a b) (later : ClockOn b c) : ClockOn a c :=
  ⟨first.not_back.trans later.not_back, later.below_max ∘ first.below_max⟩

/-- Predicate stating that an operation left the ARP cache and its hint/prefix
metadata untouched. -/
def ArpCacheUnchanged (s s' : ArrayLink) : Prop :=
  s'.neighbours = s.neighbours ∧
  s'.neighbours_used = s.neighbours_used ∧
  s'.neighbour_hint = s.neighbour_hint

theorem ArpCacheUnchanged.refl (s : ArrayLink) : ArpCacheUnchanged s s :=
  ⟨rfl, rfl, rfl⟩

theorem ArpCacheUnchanged.trans {s1 s2 s3 : ArrayLink}
    (h1 : ArpCacheUnchanged s1 s2) (h2 : ArpCacheUnchanged s2 s3) :
    ArpCacheUnchanged s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- What `Link::new` sets: the device's MTU, the room for directed broadcasts and for notices, the station's address,
which `Link::set_hardware_addr` alone changes, and the medium. -/
def settingParts (s : ArrayLink) := (s.device_mtu, s.broadcasts_capacity, s.upward_notices, s.address, s.medium)

/-- The directed broadcasts of the interface, which only `Link::set_ipv4_broadcasts` changes. -/
def broadcastParts (s : ArrayLink) := (s.ipv4_broadcasts, s.broadcasts_len)

/-- The settings and the directed broadcasts. -/
def heldParts (s : ArrayLink) := (settingParts s, broadcastParts s)

/-- The IPv4 addresses of the link, which only `Link::address4` changes. -/
def addressParts (s : ArrayLink) := (s.addresses, s.addresses_len)

/-- The IPv4 addresses and the ARP timer. Of the steps that leave the ARP table only `Link::address4` and `Link::ask_at` change them. -/
def timerParts (s : ArrayLink) := (addressParts s, s.arp_due)

/-- A step that leaves the ARP table, the settings and the directed broadcasts, moves the link's clock as `ClockOn`
says, takes no notice owed to IP, and leaves the IPv4 addresses and the ARP timer unless `moved`. -/
def TableKept (a b : ArrayLink) (moved : Prop := False) : Prop :=
  ArpCacheUnchanged a b ∧ ClockOn a.now b.now ∧ heldParts b = heldParts a ∧ a.owed_up_len.val ≤ b.owed_up_len.val ∧
    (moved ∨ timerParts b = timerParts a)

theorem TableKept.refl (a : ArrayLink) : TableKept a a :=
  ⟨.refl a, .refl _, rfl, Nat.le_refl _, .inr rfl⟩

theorem TableKept.trans {a b c : ArrayLink} (first : TableKept a b) (next : TableKept b c) : TableKept a c :=
  ⟨first.1.trans next.1, first.2.1.trans next.2.1, next.2.2.1.trans first.2.2.1, first.2.2.2.1.trans next.2.2.2.1,
    .inr ((next.2.2.2.2.resolve_left id).trans (first.2.2.2.2.resolve_left id))⟩

/-- What a step that does not write the ARP table keeps: the table, the settings, the
directed broadcasts, the notices owed to IP, the link's clock as
`ClockOn` says, a ready link, and the IPv4 addresses and the ARP timer unless `moved`. -/
structure StepKept (a b : ArrayLink) (moved : Prop := False) : Prop where
  table : TableKept a b moved
  ready : LinkReady a → LinkReady b

theorem StepKept.unchanged {a b : ArrayLink} {moved : Prop} (step : StepKept a b moved) : ArpCacheUnchanged a b := step.table.1

theorem StepKept.clock {a b : ArrayLink} {moved : Prop} (step : StepKept a b moved) : ClockOn a.now b.now := step.table.2.1

theorem StepKept.held {a b : ArrayLink} {moved : Prop} (step : StepKept a b moved) : heldParts b = heldParts a := step.table.2.2.1

theorem StepKept.broadcasts {a b : ArrayLink} {moved : Prop} (step : StepKept a b moved) : broadcastParts b = broadcastParts a :=
  congrArg (·.2) step.table.2.2.1

theorem StepKept.station {a b : ArrayLink} {moved : Prop} (step : StepKept a b moved) : b.address = a.address :=
  congrArg (·.1.2.2.2.1) step.held

theorem StepKept.notices {a b : ArrayLink} {moved : Prop} (step : StepKept a b moved) : a.owed_up_len.val ≤ b.owed_up_len.val :=
  step.table.2.2.2.1

theorem StepKept.own {a b : ArrayLink} (step : StepKept a b) : addressParts b = addressParts a :=
  congrArg (·.1) (step.table.2.2.2.2.resolve_left id)

theorem StepKept.timer {a b : ArrayLink} (step : StepKept a b) : b.arp_due = a.arp_due :=
  congrArg (·.2) (step.table.2.2.2.2.resolve_left id)

theorem StepKept.refl (a : ArrayLink) : StepKept a a := ⟨.refl a, id⟩

theorem StepKept.trans {a b c : ArrayLink} (first : StepKept a b) (next : StepKept b c) : StepKept a c :=
  ⟨first.table.trans next.table, next.ready ∘ first.ready⟩

theorem StepKept.mono {a b : ArrayLink} {moved may : Prop} (step : StepKept a b moved) (le : moved → may) :
    StepKept a b may :=
  have ⟨rows, clock, held, notices, own⟩ := step.table
  ⟨⟨rows, clock, held, notices, own.imp_left le⟩, step.ready⟩

/-- The parts `StepKept` reads. -/
def keptParts (s : ArrayLink) :=
  (s.neighbours, s.neighbours_used, s.neighbour_hint, s.now, heldParts s, timerParts s, readyParts s)

/-- A step that changes none of them. -/
theorem StepKept.kept {a b : ArrayLink} (same : keptParts b = keptParts a) : StepKept a b := by
  simp only [keptParts, Prod.mk.injEq] at same
  obtain ⟨rows, used, hint, now, settings, own, ready⟩ := same
  exact ⟨⟨⟨rows, used, hint⟩, by rw [now], settings, (congrArg (·.2.2.2.2.2.2.1.val) ready).ge, .inr own⟩, (·.unread ready)⟩

/-- `step`, after a change to other parts. -/
theorem StepKept.after {a b c : ArrayLink} (step : StepKept b c)
    (same : keptParts b = keptParts a := by exact rfl) : StepKept a c := (StepKept.kept same).trans step

/-- `step`, before a change to other parts. -/
theorem StepKept.before {a b c : ArrayLink} (step : StepKept a b)
    (same : keptParts c = keptParts b := by exact rfl) : StepKept a c := step.trans (.kept same)

/-- A step that writes rows of IPv6 addresses without the addresses. -/
theorem StepKept.rows {a b : ArrayLink}
    (rows : b.nd.own.val.map nd.Own.address = a.nd.own.val.map nd.Own.address)
    (rest : keptParts { b with nd := { b.nd with own := a.nd.own } } = keptParts a) : StepKept a b :=
  ⟨(StepKept.kept rest).table, fun ready => ready.rows rows (congrArg (·.2.2.2.2.2.2) rest)⟩

/-- A step that changes the queue of frames owed alone, and keeps its bounds. -/
theorem StepKept.owed {a b : ArrayLink}
    (rest : b = { a with owed := b.owed, owed_start := b.owed_start, owed_len := b.owed_len })
    (bounds : LinkReady a → b.owed_start.val < 8 ∧ b.owed_len.val ≤ 8) : StepKept a b := by
  refine ⟨?_, fun ready => ?_⟩
  · rw [rest]; exact .refl a
  · obtain ⟨start, len⟩ := bounds ready
    rw [rest]
    exact { ready with owed_start := start, owed_len := len }

/-- A frame owed: the ring has as many places as `LinkReady` allows frames. -/
private theorem owed_step_kept {a b : ArrayLink} (keep : LinkRecord.Keeps [.owed, .owedLen] a b)
    (room : b.owed_len = a.owed_len ∨ ∃ places back,
      Mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut a.owed = ok (places, back) ∧
        b.owed_len.val ≤ places.len.val) : StepKept a b := by
  refine ⟨⟨⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩, by rw [keep.now],
    by simp only [heldParts, settingParts, broadcastParts, keep.device_mtu, keep.broadcasts_capacity,
        keep.upward_notices, keep.address, keep.medium,
      keep.ipv4_broadcasts, keep.broadcasts_len], (congrArg (·.val) keep.owed_up_len).ge,
    .inr (by simp only [timerParts, addressParts, keep.addresses, keep.addresses_len, keep.arp_due])⟩, fun ready => ?_⟩
  have len : b.owed_len.val ≤ 8 := by
    rcases room with same | ⟨places, back, read, most⟩
    · rw [same]; exact ready.owed_len
    · have size : places.len.val = 8 := by
        change ok (a.owed.to_slice, arrayMutBack a.owed) = ok (places, back) at read
        rw [ok.injEq, Prod.mk.injEq] at read
        rw [← read.1]
        simp [Slice.len, Array.val_to_slice]
      omega
  have rest : LinkReady { b with owed_len := a.owed_len } := ready.unread (by
    simp only [readyParts, keep.nd, keep.owed_start, keep.owed_up_start, keep.owed_up_len, keep.upward_notices])
  exact { rest with owed_len := len }

theorem owe_step_kept {s s' : ArrayLink} {owed : Owed} {b : Bool}
    (h : Link.owe Mem s owed = ok (b, s')) : StepKept s s' :=
  owed_step_kept (owe_keeps_parts Mem h) (owe_room Mem h)

theorem owe_arp_unchanged {s s' : ArrayLink} {owed : Owed} {b : Bool}
    (h : Link.owe Mem s owed = ok (b, s')) : ArpCacheUnchanged s s' :=
  (owe_step_kept h).unchanged

theorem owe_nd_step_kept {s s' : ArrayLink} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd Mem s out = ok (b, s')) : StepKept s s' :=
  owed_step_kept (owe_nd_keeps_parts Mem h) (owe_nd_room Mem h)

/-- The ARP timer moves, and the rest stays. -/
theorem ask_at_step_kept {s s' : ArrayLink} {at_ : U64} (h : Link.ask_at Mem s at_ = ok s') : StepKept s s' True := by
  have keep := ask_at_keeps_parts Mem h
  refine ⟨⟨⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩, by rw [keep.now],
    by simp only [heldParts, settingParts, broadcastParts, keep.device_mtu, keep.broadcasts_capacity,
        keep.upward_notices, keep.address, keep.medium,
      keep.ipv4_broadcasts, keep.broadcasts_len], (congrArg (·.val) keep.owed_up_len).ge, .inl trivial⟩, fun ready => ready.unread ?_⟩
  simp only [readyParts, keep.nd, keep.owed_start, keep.owed_len, keep.owed_up_start, keep.owed_up_len, keep.upward_notices]

theorem address4_step_kept {s s' : ArrayLink} {req : fictionet_interface_packets.Address4Request}
    (h : Link.address4 Mem s req = ok s') : StepKept s s' True := by
  have keep := address4_keeps_parts Mem h
  refine ⟨⟨⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩, by rw [keep.now],
    by simp only [heldParts, settingParts, broadcastParts, keep.device_mtu, keep.broadcasts_capacity,
        keep.upward_notices, keep.address, keep.medium,
      keep.ipv4_broadcasts, keep.broadcasts_len], (congrArg (·.val) keep.owed_up_len).ge, .inl trivial⟩, fun ready => ?_⟩
  obtain ⟨start, len⟩ := address4_queue h ready.owed_start ready.owed_len
  have rest : LinkReady { s' with owed_start := s.owed_start, owed_len := s.owed_len } := ready.unread (by
    simp only [readyParts, keep.nd, keep.owed_up_start, keep.owed_up_len, keep.upward_notices])
  exact { rest with owed_start := start, owed_len := len }

theorem address4_arp_unchanged {s s' : ArrayLink} {req : fictionet_interface_packets.Address4Request}
    (h : Link.address4 Mem s req = ok s') : ArpCacheUnchanged s s' :=
  (address4_step_kept h).unchanged

theorem pop_owed_step_kept {s s' : ArrayLink} {offset : Usize} {item : Owed}
    (h : Link.pop_owed Mem s offset = ok (item, s')) : StepKept s s' := by
  cases (pop_owed_effect Mem s offset item s').mp h with
  | @first ring _ start len _ read _ _ next count =>
    refine .owed rfl fun ready => ⟨?_, ?_⟩
    · have size : ring.len.val = 8 := by
        rw [mem_owed_ref, ok.injEq] at read
        rw [← read]
        simp [Slice.len, Array.val_to_slice]
      obtain ⟨_, ran, value⟩ := after_spec s.owed_start ring.len (by rw [size]; exact ready.owed_start) (by scalar_tac)
      obtain rfl := Library.ok_inj (next.symm.trans ran)
      change start.val < 8
      rw [value, size]
      exact Nat.mod_lt _ (by decide)
    · have := ready.owed_len
      change len.val ≤ 8
      omega
  | @later _ _ _ _ _ len _ _ _ _ _ _ count =>
    refine .owed rfl fun ready => ⟨ready.owed_start, ?_⟩
    have := ready.owed_len
    change len.val ≤ 8
    omega

theorem advance_step_kept {s s' : ArrayLink} {now : U64}
    (h : Link.advance Mem s now = ok s') : StepKept s s' := by
  rw [advance_eq, ok.injEq] at h
  rw [← h]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, ⟨?_, fun below => ?_⟩, rfl, Nat.le_refl _, .inr rfl⟩, (·.unread)⟩
  · change s.now.val ≤ (LinkEffect.advancedNow s.now now).val
    rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _
  · change (LinkEffect.advancedNow s.now now).val < U64.max
    rw [LinkEffect.advancedNow_val]; omega

theorem advance_arp_unchanged {s s' : ArrayLink} {now : U64}
    (h : Link.advance Mem s now = ok s') : ArpCacheUnchanged s s' :=
  (advance_step_kept h).unchanged

theorem queue_up_arp_unchanged {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  have keep := queue_up_keeps_parts Mem h
  exact ⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩

/-- A notice is queued only below `limit`, so no more than the ring's 32 places are ever taken. -/
theorem queue_up_step_kept {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) (places : LinkReady s → limit.val ≤ 32) : StepKept s s' := by
  have keep := queue_up_keeps_parts Mem h
  refine ⟨⟨queue_up_arp_unchanged h, by rw [keep.now],
    by simp only [heldParts, settingParts, broadcastParts, keep.device_mtu, keep.broadcasts_capacity,
        keep.upward_notices, keep.address, keep.medium,
      keep.ipv4_broadcasts, keep.broadcasts_len], ?_,
    .inr (by simp only [timerParts, addressParts, keep.addresses, keep.addresses_len, keep.arp_due])⟩, fun ready => ?_⟩
  · cases (queue_up_effect Mem s item limit b s').mp h with
    | full _ => exact Nat.le_refl _
    | @queued _ _ len _ _ _ _ _ _ _ _ _ count => change s.owed_up_len.val ≤ len.val; omega
  · cases (queue_up_effect Mem s item limit b s').mp h with
    | full _ => exact ready
    | @queued _ _ len _ _ _ room _ _ _ _ _ count =>
      have := places ready
      exact { ready with owed_up_len := by change len.val ≤ 32; omega }

end LinkLayerArp
