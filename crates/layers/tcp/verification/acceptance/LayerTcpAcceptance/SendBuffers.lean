import LayerTcpAcceptance.CallAnswers
import LayerTcpAcceptance.SettleFormMeets
import TcpLayer.Lemmas.NoHangs.Fixed.BufLen
import TcpLayer.Lemmas.NoHangs.Fixed.Place
import TcpLayer.Lemmas.NoHangs.KeepsSettle
import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Top.Answers.Send

/-! # Each place has the send buffer the caller gave it

`SizedRel` is the relation of `tcp_meets_settle_form` and that the arenas of the host are those of
the host the constructor gave (`Fixed`). Then a row's send buffer has the octets of the caller's
arena at its place (`SendBuffer`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerNoHangs TcpLayerAnswers

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s start : Tcp M Bf Rn Rw Ow}

/-- The rows of a new host have the send buffers of the caller's rows. -/
theorem startTcp_send_storage (laws : TcpStorageLaws mem) (made : startTcp mem c = ok (some start))
    {slot : Usize} {row : conn.Conn Bf Rn}
    (present : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row start.rows slot = ok (some row)) :
    ∃ original,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row c.arenas.rows slot = ok (some original) ∧
      row.send_buffer.storage = original.send_buffer.storage := by
  obtain ⟨host, new, rows, -⟩ := startTcp_new made
  rw [rows] at present
  obtain ⟨original, found, reset⟩ := TcpLayerTop.new_rows laws.rows new present
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, same, _⟩ :=
    TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ original row reset
  exact ⟨original, found, same⟩

/-- The send buffer of a row is as long as the caller's at its place. -/
theorem sendBuffer_of_fixed (laws : TcpStorageLaws mem) (made : startTcp mem c = ok (some start))
    (kept : Fixed mem start s) {slot : Usize} {row : conn.Conn Bf Rn} (present : SlotSome mem s slot row) :
    SendBuffer mem c slot (sendSize laws row) := by
  obtain ⟨first, there, same⟩ := kept.symm.sendBuffer present
  obtain ⟨original, found, storage⟩ := startTcp_send_storage laws made there.choose_spec.2.2
  refine ⟨original, _, found, (bufLaw laws).as_ref original.send_buffer.storage, ?_⟩
  rw [storage, bufLen_eq_view laws, bufLen_eq_view laws] at same
  exact same

/-- The relation of `tcp_meets_settle_form`, with the arenas of the host the constructor gave. -/
def SizedRel (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (c : TcpInit M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h ∧
    ∃ start, startTcp mem c = ok (some start) ∧ Fixed mem start s

theorem sized_starts (laws : TcpStorageLaws mem) (counts : Counts mem) :
    Starts (startTcp mem) (SizedRel mem laws) := by
  intro c
  obtain ⟨o, made, start⟩ := gives_starts (laws := laws) counts c
  refine ⟨o, made, fun s given => ⟨start s given, s, ?_, .refl s⟩⟩
  rw [made, given]

theorem sized_meets (laws : TcpStorageLaws mem) (c : TcpInit M Bf Rn Rw Ow) :
    MeetsRfc (tcpTakes mem) (tcpHostApiWithSettleOn mem c.deviceMtu.val)
      (settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (SizedRel mem laws c)
      (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) :=
  (tcp_meets_settle_form (laws := laws)).restrict
    ((Keeps.some fun start => keeps_fixed_settle (laws := laws) (config := c.host mem) (key := c.key)
      (cookieKey := c.cookieKey) (deviceMtu := c.deviceMtu.val) start).of_sub
      fun ⟨_, _, given⟩ => ⟨_, _, given.1.2.choose_spec.1⟩)

theorem SizedRel.sendBuffer {l : List TcpSettleEv} {h : List LayerEvSettle}
    (given : SizedRel mem laws c s l h) {slot : Usize} {row : conn.Conn Bf Rn}
    (present : SlotSome mem s slot row) : SendBuffer mem c slot (sendSize laws row) :=
  let ⟨_, made, kept⟩ := given.2
  sendBuffer_of_fixed laws made kept present

/-- The place of each name an OPEN gave has a row. -/
theorem SizedRel.seated {l : List TcpSettleEv} {h : List LayerEvSettle} (given : SizedRel mem laws c s l h) :
    Seated mem s (project l) :=
  given.1.2.seated

end TcpLayerAcceptance
