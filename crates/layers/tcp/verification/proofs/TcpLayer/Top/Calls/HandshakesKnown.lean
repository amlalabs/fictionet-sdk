import TcpLayer.Top.Calls.HeedsKept
import TcpLayer.Top.Calls.NumbersFrom
import TcpLayer.Top.Join.SteadyInv

/-! # What a host keeps of the connections that are being opened

`HandshakesKnown`: a listener's connection never waits for the peer to open it (`Settled`), and none outlasted the error that ends
it (`HeedsErrors`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
  {l es : List (CallsEv Msg)} {h xs : List LayerEv}

theorem _root_.TcpLayerTopRowsInvPlus.TcpTopInvPlus.counted (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    Counted mem s :=
  have ⟨_, _, rows, _⟩ := inv.witness
  rows.1.count_ok.imp fun _ => And.left

structure HandshakesKnown (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop where
  settled : ∀ ⦃i row⦄, SlotSome mem s i row → Settled row
  heeds : HeedsErrors mem s l

theorem HandshakesKnown.start (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] h) :
    HandshakesKnown mem s [] where
  settled _ _ slot _ := by rw [closed_of_start initial slot]; exact ⟨nofun, nofun⟩
  heeds _ _ slot state := nomatch (closed_of_start initial slot).symm.trans state

theorem HandshakesKnown.steady (known : HandshakesKnown mem s l)
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) ⦃i row⦄ (slot : SlotSome mem s i row) : Steady row :=
  .of_settled inv slot (known.settled slot)

/-- Each row of `s'` was one of `s`, and is settled if that one was. -/
def SettledKept (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ ⦃i row⦄, SlotSome mem s' i row → ∃ old, SlotSome mem s i old ∧ (Settled old → Settled row)

theorem SettledKept.of_rel (rows : RowsRel mem (fun _ old row => Settled old → Settled row) s s') : SettledKept mem s s' :=
  fun i row => rows.back i row

theorem SettledKept.of_rows (same : s'.rows = s.rows) : SettledKept mem s s' := .of_rel (.of_rows (fun _ _ => id) same)

/-- A step that writes one row, which takes no SYN. -/
theorem SettledKept.of_write (laws : TcpStorageLaws mem) {at_ : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back))
    (written : s'.rows = back (some row))
    (kept : ∀ seat, RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst seat row old) : SettledKept mem s s' :=
  .of_rel (.of_write laws select written (fun _ _ => id) fun was =>
    ((kept default).number.settled.resolve_left id was).1)

/-- A step that takes neither a SYN nor an ICMP error. -/
theorem HandshakesKnown.kept (known : HandshakesKnown mem s l) (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (inv' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (rows : SettledKept mem s s')
    (none_ : ∀ proto e, .below (.Upward (.Error proto e)) ∉ xs) : HandshakesKnown mem s' (l ++ es) where
  settled _ _ slot := have ⟨_, prior, kept⟩ := rows slot; kept (known.settled prior)
  heeds := known.heeds.kept inv inv' none_

/-- A step that logs nothing. -/
theorem HandshakesKnown.of_same_log (known : HandshakesKnown mem s l)
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (inv' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l h) (rows : SettledKept mem s s') :
    HandshakesKnown mem s' l := by
  simpa only [List.append_nil] using
    known.kept (es := []) (xs := []) inv (by simpa only [List.append_nil] using inv') rows nofun

/-- It speaks of the host's log only. -/
theorem HandshakesKnown.of_hosts (known : HandshakesKnown mem s l) {l' : List (CallsEv Msg)} (same : toHostLog l' = toHostLog l) :
    HandshakesKnown mem s l' :=
  ⟨known.settled, fun i row slot state => by unfold HeedsIcmp; rw [same]; exact known.heeds slot state⟩

/-- Calls that take no SYN leave the rows settled. -/
theorem NumbersKept.settled {scope : Scope} (numbers : NumbersKept mem scope s s')
    (takes : ¬ scope.takes := by exact id) : SettledKept mem s s' := fun i row ⟨n, counted, inside, read⟩ =>
  have ⟨old, prior, number⟩ := numbers.rows i row read
  ⟨old, ⟨n, numbers.count.symm.trans counted, inside, prior⟩, fun was => (number.settled.resolve_left takes was).1⟩

end TcpTop
