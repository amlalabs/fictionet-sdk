import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Top.Join.WaitersHeld

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpProtoSpec.HostForm
open TcpLayerTopArriveOver TcpLayerTopRowsInvPlus TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  {now : U64} {b : Bl}

/-- The carried arrival also explains every retired wait in its log suffix. -/
abbrev ArriveWithWaits (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  ArriveOblOver mem config key cookieKey deviceMtu
    (fun next after crossed =>
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next after crossed ∧
      RetiresWaits mem s next (after.drop l.length)) s l h now b

/-- An arrival that took its input and explains every wait it retired. -/
abbrev TakenWithWaits (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  TakenOver mem config key cookieKey deviceMtu
    (fun next after crossed =>
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next after crossed ∧
      RetiresWaits mem s next (after.drop l.length)) s l h now b

theorem TakenWithWaits.over
    (receipt : TakenWithWaits mem laws config key cookieKey deviceMtu s l h now b) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := TakenOver.over receipt

theorem ArriveWithWaits.toPlus
    (receipt : ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b :=
  ArriveOblOver.mono (fun _ _ _ keeps => keeps.1) receipt

theorem ArriveWithWaits.of_cleared
    (receipt : ArriveOblOver mem config key cookieKey deviceMtu
      (fun next after crossed =>
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next after crossed ∧
        ClearsWaits mem s next (after.drop l.length)) s l h now b) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b :=
  ArriveOblOver.mono (fun _ _ _ kept => ⟨kept.1, kept.2.toRetiresWaits⟩) receipt

/-- A native run and its row frame supply the carried wait receipt. -/
theorem ArriveWithWaits.of_retirement
    (receipt : ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b)
    (run : Tcp.arrive_ready mem s now b = ok (.Done, next))
    (retired : ∀ es, RetiresWaits mem s next es) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨answer, out, read, hands, steps⟩ := receipt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans run))
  refine ⟨.Done, _, read, hands, ?_⟩
  rcases steps with ⟨es, kept, atTime, onTime, _, _⟩ |
    ⟨same, owes, control, es, kept, atTime, onTime⟩
  · exact .inl ⟨es, ⟨kept, retired _⟩, atTime,
      onTime, (fun held => by cases held), fun _ up => by cases up⟩
  · exact .inr ⟨same, owes, control, es, ⟨kept, retired _⟩,
      atTime, onTime⟩

theorem ArriveWithWaits.of_stable
    (receipt : ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b)
    (run : Tcp.arrive_ready mem s now b = ok (.Done, next))
    (stable : RowsRel mem
      (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6) s next) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b :=
  .of_retirement receipt run (fun _ => RetiresWaits.of_stable stable)

theorem RetiresWaits.of_synchronized_slot {at_ : Usize} {selected : conn.Conn Bf Rn}
    {es : List (CallsEv Msg)}
    (slot : SlotSome mem s at_ selected) (synced : TcpEffect.Synchronized selected.incarnation.state)
    {opens : conn.Ends → Prop} (kept : RowsKept mem s next opens)
    (other : ∀ i, i ≠ at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) :
    RetiresWaits mem s next es := by
  intro i old row first last _ live changed
  by_cases chosen : i = at_
  · subst i
    obtain ⟨prior, seen, same⟩ := kept.back at_ row last
    obtain rfl := SlotSome.unique slot seen
    obtain rfl := SlotSome.unique slot first
    exact (changed (same.active_waits synced live)).elim
  · obtain ⟨_, _, _, firstRead⟩ := first
    obtain ⟨_, _, _, lastRead⟩ := last
    obtain rfl := Option.some.inj (Library.ok_inj (lastRead.symm.trans ((other i chosen).trans firstRead)))
    exact (changed rfl).elim

theorem arrive_with_waits_of_records
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      ArriveOblOver mem config key cookieKey deviceMtu
        (fun next after crossed =>
          (TcpTopRel mem laws config key cookieKey deviceMtu next after crossed ∧
            RecordsStep mem laws config key cookieKey deviceMtu s cs next after) ∧
          RetiresWaits mem s next (after.drop l.length)) s l h now b) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  exact ArriveOblOver.mono
    (fun _ _ _ kept => ⟨TcpTopInvPlus.of_step kept.1.1 kept.1.2 records, kept.2⟩)
    (step cs reads rows notBefore due)

theorem arrive_with_waits_of_rows_same
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      ArriveOblOver mem config key cookieKey deviceMtu
        (RowsSameAt mem laws config key cookieKey deviceMtu s cs) s l h now b) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
  refine arrive_with_waits_of_records H fun cs reads rows notBefore due => ?_
  refine ArriveOblOver.mono (fun _ _ _ same => ?_) (step cs reads rows notBefore due)
  obtain ⟨related, count, row, reads, rows, notBefore, due⟩ := same
  exact ⟨⟨related, TcpLayerTopRowsInvPlusArrive.recordsStep_of_rowsSame count row reads rows notBefore due⟩,
    RetiresWaits.of_stable (.of_reads (fun _ _ => rfl) count (fun i => .inl (row i)))⟩

end TcpLayerTopJoin
