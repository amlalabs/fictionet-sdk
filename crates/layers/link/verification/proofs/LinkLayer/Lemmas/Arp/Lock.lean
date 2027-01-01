import LinkLayer.Effect.Merge
import LinkLayer.Effect.Arp
import LinkLayer.Inv.State.Memory
import RfcFormLinkCalls.Taught

/-! # The one-second lock of the ARP merge (call 7), native against the spec

`Link::merge` keeps a held row as it is when `mergeLocks` holds, and writes
`heldRow` otherwise. `Arp.receiveWithLock` (rfc/link) keeps an entry when
`Arp.mergeOverrides` is false, and otherwise gives it the hardware address of
the packet and the times `Times.merge`. For the entry of a row (`rowEntry`)
the two are the same (`merged_entry`), if `Link::arp` read the packet as the
spec does (`Hears`, `hears_arpHeard`).

`receiveWithLock_of_ignores` reads the early exits of `receiveWithLock` off
RFC 826's `receive`: a packet `receive` ignores whatever the table is changes
no timed table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

theorem lock_ms_val : LOCK_MS.val = 1000 := by
  unfold LOCK_MS
  rfl

/-- What `heard` says of the packet `p` to the station `st` is what the spec reads in it. -/
structure Hears (st : _root_.Link.Arp.Station) (p : _root_.Link.Arp.Packet) (heard : Heard) : Prop where
  claims : LinkEffect.claimsAddress heard = _root_.Link.Arp.claims st p
  confirms : LinkEffect.confirms heard = _root_.Link.Arp.confirms st p

/-- `Link::arp` reads in a packet what the spec does. -/
theorem hears_arpHeard {st : _root_.Link.Arp.Station} {p : _root_.Link.Arp.Packet} {op : U16} {sender target : U32}
    {senderLink targetLink : Std.Array U8 6#usize} {forUs : Bool} (opcode : p.op = op.val)
    (sha : p.sha = senderLink.val.map _root_.Link.ofWire) (tha : p.tha = targetLink.val.map _root_.Link.ofWire)
    (spa : p.spa = bytes4 sender) (tpa : p.tpa = bytes4 target) (own : st.addrs.contains (p.pro, p.tpa) = forUs) :
    Hears st p (LinkEffect.arpHeard op forUs (sender = target) (targetLink.val == senderLink.val)) := by
  have links : (p.tha == p.sha) = (targetLink.val == senderLink.val) := by
    rw [tha, sha, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact (List.map_injective_iff.mpr fun _ _ h => LinkNdHostRfc.ofWire_inj h).eq_iff
  have addresses : (p.spa == p.tpa) = decide (sender = target) := by
    rw [spa, tpa, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨bytes4_inj, congrArg bytes4⟩
  have code (x : U16) : (p.op == x.val) = decide (op = x) := by
    rw [opcode, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  have request : (p.op == _root_.Link.Arp.opRequest) = decide (op = 1#u16) := code 1#u16
  have reply : (p.op == _root_.Link.Arp.opReply) = decide (op = 2#u16) := code 2#u16
  constructor
  all_goals
    simp only [_root_.Link.Arp.claims, _root_.Link.Arp.confirms, _root_.Link.Arp.isGratuitous, bne, links, addresses, request,
      reply, own, LinkEffect.arpHeard]
    by_cases one : op = 1#u16
    · subst one
      cases forUs <;> by_cases same : sender = target <;> simp [same, LinkEffect.claimsAddress, LinkEffect.confirms]
    · by_cases two : op = 2#u16
      · subst two
        cases forUs <;> by_cases same : sender = target <;> cases targetLink.val == senderLink.val <;>
          simp [same, LinkEffect.claimsAddress, LinkEffect.confirms]
      · cases forUs <;> by_cases same : sender = target <;>
          simp [same, one, two, LinkEffect.claimsAddress, LinkEffect.confirms]

/-- The entry of the row `n` in RFC 826's table, with its times. -/
def rowEntry (n : Neighbour) : _root_.Link.Arp.Entry × _root_.Link.Arp.Times :=
  (⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, _root_.Link.Calls.timesOf n)

private theorem links_ne (n : Neighbour) (link : Std.Array U8 6#usize) :
    (n.link.val.map _root_.Link.ofWire != link.val.map _root_.Link.ofWire) = (n.link.val != link.val) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  exact (List.map_injective_iff.mpr fun _ _ h => LinkNdHostRfc.ofWire_inj h).ne_iff

/-- What `merge` writes over the row `n` is what the rule makes of its entry. -/
theorem heldRow_entry (n : Neighbour) (link : Std.Array U8 6#usize) (expiry now : U64) (heard : Heard) :
    rowEntry (LinkEffect.heldRow n link expiry now heard) =
      ({ (rowEntry n).1 with sha := link.val.map _root_.Link.ofWire },
        (rowEntry n).2.merge now.val ((rowEntry n).1.sha != link.val.map _root_.Link.ofWire) (LinkEffect.confirms heard)) := by
  simp only [rowEntry, LinkEffect.heldRow, LinkEffect.startsLock, _root_.Link.Calls.timesOf, _root_.Link.Arp.Times.merge, links_ne]
  split <;> simp only [*, ↓reduceIte, Bool.false_eq_true]

/-- The held row `n` once `link` is merged into it at `now`: as it was while the lock holds. -/
def mergedInto (n : Neighbour) (link : Std.Array U8 6#usize) (expiry now : U64) (heard : Heard) : Neighbour :=
  if LinkEffect.mergeLocks heard n link now then n else LinkEffect.heldRow n link expiry now heard

/-- The spec's merge overrides the entry of a row in date exactly when the lock of `merge` does not hold. -/
private theorem overrides_eq {st : _root_.Link.Arp.Station} {p : _root_.Link.Arp.Packet} {heard : Heard} {n : Neighbour}
    {link : Std.Array U8 6#usize} {now : U64} (hears : Hears st p heard) (sha : p.sha = link.val.map _root_.Link.ofWire)
    (live : now.val < n.until.val) :
    _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs now.val n.changed.val (n.link.val.map _root_.Link.ofWire) st p =
      !LinkEffect.mergeLocks heard n link now := by
  have window : decide (now < core.num.U64.saturating_add n.changed LOCK_MS) =
      !decide (n.changed.val + _root_.Link.Station.lockMs ≤ now.val) := by
    have sum := Library.u64_saturating_add_val n.changed LOCK_MS
    have most := n.until.hBounds
    rw [lock_ms_val, LinkLayerState.u64_max_nat] at sum
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not, UScalar.lt_equiv, sum,
      _root_.Link.Station.lockMs]
    simp only [UScalarTy.numBits] at most
    omega
  unfold _root_.Link.Arp.mergeOverrides LinkEffect.mergeLocks
  rw [← hears.claims, window, ← links_ne, sha, bne]
  cases LinkEffect.claimsAddress heard <;> cases n.link.val.map _root_.Link.ofWire == link.val.map _root_.Link.ofWire <;> simp

/-- `merge` and the spec do the same to the entry of a row in date. -/
theorem merged_entry {st : _root_.Link.Arp.Station} {p : _root_.Link.Arp.Packet} {heard : Heard} {n : Neighbour}
    {link : Std.Array U8 6#usize} {expiry now : U64} (hears : Hears st p heard)
    (sha : p.sha = link.val.map _root_.Link.ofWire) (live : now.val < n.until.val) :
    (if _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs now.val (rowEntry n).2.changed (rowEntry n).1.sha st p then
      ({ (rowEntry n).1 with sha := p.sha },
        (rowEntry n).2.merge now.val ((rowEntry n).1.sha != p.sha) (_root_.Link.Arp.confirms st p))
      else rowEntry n) = rowEntry (mergedInto n link expiry now heard) := by
  rw [show (rowEntry n).2.changed = n.changed.val from rfl,
    show (rowEntry n).1.sha = n.link.val.map _root_.Link.ofWire from rfl, overrides_eq hears sha live, mergedInto]
  cases LinkEffect.mergeLocks heard n link now with
  | true => rfl
  | false => rw [sha, ← hears.confirms]; exact (heldRow_entry n link expiry now heard).symm

/-- A packet RFC 826's `receive` ignores on every table changes no timed table
under the lock-time profile clause either. -/
theorem receiveWithLock_of_ignores {lockMs now : Nat} {st : _root_.Link.Arp.Station}
    {chk : _root_.Link.Arp.OptionalChecks} {tbl : _root_.Link.Arp.TimedTable}
    {p : _root_.Link.Arp.Packet}
    (ignores : ∀ t, _root_.Link.Arp.receive st chk t p = (t, none)) :
    _root_.Link.Arp.receiveWithLock lockMs now st chk tbl p = (tbl, none) := by
  have probe := ignores [⟨p.pro, p.spa, p.sha ++ [0]⟩]
  unfold _root_.Link.Arp.receive at probe
  unfold _root_.Link.Arp.receiveWithLock
  by_cases h1 : p.hrd ≠ st.hrd
  · simp [h1]
  simp only [h1, ↓reduceIte] at probe ⊢
  by_cases h2 : chk.hln ∧ p.sha.length ≠ st.hw.length
  · simp [h2]
  simp only [h2, ↓reduceIte] at probe ⊢
  cases hf : st.addrs.find? (·.1 == p.pro) with
  | none => rfl
  | some pair =>
    rw [hf] at probe
    dsimp only at probe ⊢
    by_cases h3 : chk.pln ∧ p.spa.length ≠ pair.2.length
    · simp [h3]
    simp only [h3, ↓reduceIte] at probe
    exfalso
    have changed : ∀ x : _root_.Link.Arp.Table × Option _root_.Link.Arp.Reply,
        x.1.head?.map (·.sha) = some p.sha → x ≠ ([⟨p.pro, p.spa, p.sha ++ [0]⟩], none) := by
      intro x hx same
      rw [same] at hx
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      have := congrArg List.length hx
      simp at this
    refine changed _ ?_ probe
    split_ifs <;> simp

end LinkLayerArp
