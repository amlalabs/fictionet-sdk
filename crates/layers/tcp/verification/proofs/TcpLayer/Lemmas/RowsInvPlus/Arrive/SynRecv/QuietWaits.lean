import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Join.WaitersHeld

/-! A quiet SYN-RECEIVED arrival that clears the selected row's wait on
returning to LISTEN carries the exact ending event. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus
open TcpLayerTopArriveOver TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A single-row write keeps the wait when it leaves the connection live. -/
theorem clears_waits_of_write {at_ : Usize} {old next : conn.Conn Bf Rn}
    {before final : Tcp M Bf Rn Rw Ow} {events : List (CallsEv Msg)}
    (slot : SlotSome mem before at_ old)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows at_ = ok (some next))
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows j)
    (marker : next.incarnation.state ≠ .Closed → next.incarnation.wait_v6 = old.incarnation.wait_v6) :
    ClearsWaits mem before final events := by
  intro i prior row early late _ live changed
  obtain ⟨_, _, _, last⟩ := late
  by_cases selected : i = at_
  · subst i
    obtain rfl := SlotSome.unique early slot
    obtain rfl := Option.some.inj (Library.ok_inj (last.symm.trans read))
    exact (changed (marker live)).elim
  · obtain ⟨_, _, _, first⟩ := early
    obtain rfl := Option.some.inj (Library.ok_inj (last.symm.trans ((other i selected).trans first)))
    exact (changed rfl).elim

theorem waitedRow_marker {old row : conn.Conn Bf Rn}
    (marker : row.incarnation.state ≠ .Closed → row.incarnation.wait_v6 = old.incarnation.wait_v6) :
    (TcpEffect.waitedRow row).incarnation.state ≠ .Closed →
      (TcpEffect.waitedRow row).incarnation.wait_v6 = old.incarnation.wait_v6 := by
  obtain ⟨_, _, shaped, _⟩ := TcpEffect.waitedRow_shape row
  rw [shaped]
  exact marker

/-- A taken segment and the selected row's wait ending, over the same event list. -/
def TakenQuietWaits (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (b : Bl) : Prop :=
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ final events, Tcp.arrive_ready mem s now b = ok (.Done, final) ∧
    TcpTopInvPlus mem laws config key cookieKey deviceMtu final (l ++ events) (h ++ .below b :: answer .Done) ∧
    form.At (form.clock l now) events ∧ OnTime form l events (form.clock l now) (form.clock l now) ∧
    ClearsWaits mem s final events

abbrev QuietArrive (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (b : Bl) : Prop :=
  ArriveOblOver mem config key cookieKey deviceMtu
    (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
      ClearsWaits mem s final (log.drop l.length)) s l h now b

theorem TakenQuietWaits.toQuietArrive {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (taken : TakenQuietWaits mem laws config key cookieKey deviceMtu s l h now b) :
    QuietArrive mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨final, events, run, kept, atTime, onTime, ended⟩ := taken
  exact ⟨.Done, final, run, trivial, .inl
    ⟨events, ⟨kept, by simpa using ended⟩, atTime, onTime, nofun, nofun⟩⟩

/-- A native arrival whose selected row is known through its writeback. -/
theorem QuietArrive.of_run {s final : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (base : ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b)
    (run : Tcp.arrive_ready mem s now b = ok (.Done, final))
    (ended : ∀ events, ClearsWaits mem s final events) :
    QuietArrive mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨answer, after, ran, hands, steps⟩ := base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  rcases steps with ⟨events, kept, atTime, onTime, _, _⟩ |
    ⟨_, owes, control, events, kept, atTime, onTime⟩
  · exact ⟨.Done, after, ran, hands, .inl ⟨events, ⟨kept, ended _⟩, atTime, onTime, nofun, nofun⟩⟩
  · exact ⟨.Done, after, ran, hands, .inr ⟨rfl, owes, control, events, ⟨kept, ended _⟩, atTime, onTime⟩⟩

end TcpLayerTopRowsInvPlusArriveSynRecv
