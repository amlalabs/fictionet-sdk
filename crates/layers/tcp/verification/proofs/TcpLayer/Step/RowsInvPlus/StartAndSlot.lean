import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Start.TcpNewInv
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery
open TcpLayerTopArriveOver

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The carried relation from the plain one and the row records of its
witness. -/
theorem TcpTopInvPlus.ofRel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (records : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → RecordsInv deviceMtu laws s cs) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨H.kept, H.clock_inv, H.host_queue,
    ⟨cs, reads, ⟨rows, records cs reads rows⟩, notBefore, due⟩, H.only_logged, H.opened⟩

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

theorem LastRecords.of_eq_snoc {row : conn.Conn Bf Rn} {L init : List (Inc Msg)} {inc : Inc Msg}
    (hL : L = init ++ [inc]) (h : RowRecords deviceMtu lwE row inc)
    (arming : row.orphaned = true → row.state = .FinWait2 → OrphanDeadlineMatches row inc)
    (retry : TcpLayerPathRetry.RowRetry lwE row (init ++ [inc]) := by retry_kept)
    (expiry : TcpLayerSynExpiry.Row row inc := by expiry_kept) :
    LastRecords deviceMtu lwE row L := by
  subst hL
  exact LastRecords.snoc h arming retry expiry

end

/-- Before any event no row has a four-tuple: a connected row's last log
names its record, and the empty log names nothing. No OPEN numbered a row yet. -/
theorem recordsInv_of_empty {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs [])
    (settled : ∀ i row, SlotSome mem s i row → TcpLayerTopStart.InitialRowFacts laws (config.places (slotRecordId i row)) row) :
    RecordsInv deviceMtu laws s cs := by
  intro i row slot
  refine ⟨?_, .of_unnumbered (settled i row slot).unnumbered (settled i row slot).empty⟩
  by_cases four : HasFourTuple row.state
  · obtain ⟨inc0, _, matches0, _⟩ := (rows.connected slot four).matched
    have named := matches0.in_names
    simp [toHostLog, names] at named
  · exact LastRecords.of_not_four four

/-- **The start, carried.** -/
theorem tcp_new_inv_plus
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ (tcpHostConfig mem config arenas.rows) key none 0#u32 s₀ [] [] :=
  TcpTopInvPlus.ofRel
    (TcpLayerTopStart.tcp_new_inv mem hBuf hRuns hRows hOwed config arenas key s₀ start)
    (fun _ _ rows => recordsInv_of_empty rows
      (TcpLayerTopStart.tcp_new_inv_keyed_with_planning_flight mem hBuf hRuns hRows hOwed config
        arenas key s₀ start none 0#u32 (Or.inl rfl)).2.2.2.2.2)

/-- **The one-slot step, carried** (`TcpLayerTopFrameHostRows.rowsInv_after`). -/
theorem rowsInvPlus_after {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey))
    (hclk' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ evs))
    (C : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) at_ row' inc2)
    (P : TcpLayerTopFrameHost.ChangedPairs mem s' at_ row')
    (live : row.state ≠ .Closed)
    (stillReopen : row'.state ≠ .Closed → row'.reopen = row.reopen)
    (ordinary : ∀ n x t, HostEv.conn n x ∈ toHostLog evs → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (hnew : RowRecords deviceMtu (runsLaw laws) row' inc2)
    (arming : OrphanDeadlineStep row row' inc inc2)
    (retry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row' (init ++ [inc2]) := by retry_kept)
    (ends : RowEnd (bufLaw laws) row (init ++ [inc]) →
      RowEnd (bufLaw laws) row' (init ++ [inc2]) := by row_end_kept)
    (way : HostOneWay inc.proto (toHostLog evs) := by
      first | exact Or.inl rfl | assumption)
    (grows : TimerRunsWhileKept cs' l → TimerRunsWhileKept cs' (l ++ evs) := by exact (·.append))
    (expiry : TcpLayerSynExpiry.Row row inc → TcpLayerSynExpiry.Row row' inc2 := by expiry_kept) :
    RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) :=
  ⟨TcpLayerTopFrameHostRows.rowsInv_after H hR hRows.1 hR' hclk' C P live stillReopen ordinary way grows,
    recordsInv_after H hRows.2 hnew arming retry ends expiry⟩

end

#print axioms tcp_new_inv_plus
#print axioms rowsInvPlus_after
#print axioms TcpTopInvPlus.ofRel
end TcpLayerTopRowsInvPlus
