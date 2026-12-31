import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Cookie.Tag

/-! # The `arrive` obligation over a given relation

`ArriveObl` relates every state an arrival reaches (the arrival's, the held
unit's release, the refusal from above, the untaken record's) by `TcpTopRel`.
`ArriveOblOver Rel` is the same obligation with `Rel` in its place, so a step
can say more of the states it reaches (`RowsKeptAt`: the same rows and the
same witness), and `ArriveOblOver.mono` weakens it back.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopArriveOver

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `HeldThen` over a larger relation. -/
theorem heldThen_mono {S E B U W D Bl' Ab Rq Rd Rf Ur Q A N K : Type}
    {m : fictionet_core.layer.Takes S Bl' Ab Rf Ur Rq Rd N K} {r : Machines.Rfc E B U W D}
    {backUp : Ur → Ab → Prop}
    {Rel Rel' : S → List E → List (Machines.Calls.Ev Bl' Ab Rq Ur Rd Rf Q A N) → Prop}
    (mono : ∀ s l h, Rel s l h → Rel' s l h) {s : S} {l : List E}
    {h : List (Machines.Calls.Ev Bl' Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (H : HeldThen m r backUp Rel s l h now) :
    HeldThen m r backUp Rel' s l h now := by
  obtain ⟨⟨s1, es1, rel1, rest1⟩, ⟨o, ho, hx⟩⟩ := H
  refine ⟨⟨s1, es1, rel1, mono _ _ _ rest1.1, rest1.2⟩, ⟨o, ho, fun x hox => ?_⟩⟩
  obtain ⟨⟨s2, es2, rel2, rest2⟩, refused⟩ := hx x hox
  refine ⟨⟨s2, es2, rel2, mono _ _ _ rest2.1, rest2.2⟩, fun why hwhy => ?_⟩
  obtain ⟨k, hk, s3, es3, rel3, rest3⟩ := refused why hwhy
  exact ⟨k, hk, s3, es3, rel3, mono _ _ _ rest3.1, rest3.2⟩

/-- The `arrive` obligation with every state it relates (`Rel`) given. -/
def ArriveOblOver (mem : memory.Memory M Bf Rn Rw Ow)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let m := tcpTakes mem
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ a s', Tcp.arrive_ready mem s now b = ok (a, s') ∧ Hands tcpBack b a ∧
    ((∃ es, Rel s' (l ++ es) (h ++ .below b :: answer a) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r (fun _ _ => True) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ x, a = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ OwesReply mem s now ∧
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record b)) ∧
      ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

/-- `ArriveObl` is `ArriveOblOver` at `TcpTopRel`. -/
theorem arriveObl_iff_over {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} :
    TcpLayerTopAssembly.ArriveObl mem laws config key cookieKey deviceMtu s l h now b ↔
      ArriveOblOver mem config key cookieKey deviceMtu (TcpTopRel mem laws config key cookieKey deviceMtu) s l h now b := Iff.rfl

/-- `ArriveOblOver` over a larger relation. -/
theorem ArriveOblOver.mono {Rel Rel' : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    (mono : ∀ s l h, Rel s l h → Rel' s l h) {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : ArriveOblOver mem config key cookieKey deviceMtu Rel s l h now b) :
    ArriveOblOver mem config key cookieKey deviceMtu Rel' s l h now b := by
  obtain ⟨a, s', arr, hands, taken | offered⟩ := H
  · obtain ⟨es, rel, at_, on, held, refused⟩ := taken
    refine ⟨a, s', arr, hands, Or.inl ⟨es, mono _ _ _ rel, at_, on,
      fun ha => heldThen_mono mono (held ha), fun x hx why hwhy => ?_⟩⟩
    obtain ⟨s'', es', ref, rel', rest⟩ := refused x hx why hwhy
    exact ⟨s'', es', ref, mono _ _ _ rel', rest⟩
  · obtain ⟨hd, owes, ctl, es, rel, rest⟩ := offered
    exact ⟨a, s', arr, hands, Or.inr ⟨hd, owes, ctl, es, mono _ _ _ rel, rest⟩⟩

/-- The taken branch of `ArriveOblOver` at `Rel`: the arrival is answered `Done` and its
record is taken below. -/
def TakenOver (mem : memory.Memory M Bf Rn Rw Ow) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (b : Bl) :
    Prop :=
  ∃ s' es, Tcp.arrive_ready mem s now b = ok (.Done, s') ∧ Rel s' (l ++ es) (h ++ [.below b]) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)

/-- A taken arrival meets its obligation through the taken branch. -/
theorem TakenOver.over {Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : TakenOver mem config key cookieKey deviceMtu Rel s l h now b) :
    ArriveOblOver mem config key cookieKey deviceMtu Rel s l h now b := by
  obtain ⟨s', es, arrived, related, atTime, onTime⟩ := H
  exact ⟨.Done, s', arrived, trivial,
    Or.inl ⟨es, related, atTime, onTime, (fun held => by cases held), (fun _ up => by cases up)⟩⟩

theorem TakenOver.mono {Rel Rel' : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    (f : ∀ s l h, Rel s l h → Rel' s l h)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : TakenOver mem config key cookieKey deviceMtu Rel s l h now b) :
    TakenOver mem config key cookieKey deviceMtu Rel' s l h now b := by
  obtain ⟨s', es, arrived, related, atTime, onTime⟩ := H
  exact ⟨s', es, arrived, f _ _ _ related, atTime, onTime⟩

/-- A state related to the grown log `l'` whose rows are those of `s` and whose
witness is `cs`, the witness of `s`. -/
def RowsKeptAt (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (s' : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg)) (h' : List LayerEv) : Prop :=
  TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧ s'.rows = s.rows ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs l' ∧ NotBeforeInv deviceMtu mem laws s' cs l' ∧ DueInv deviceMtu mem laws s' cs l'

/-- `ArriveObl` from its form over `RowsKeptAt`. -/
theorem ArriveOblOver.toArriveObl_of_rowsKept {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key cookieKey deviceMtu (RowsKeptAt mem laws config key cookieKey deviceMtu s cs) s l h now b) :
    TcpLayerTopAssembly.ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => hr.1) H

/-- A state related to the grown log `l'` whose row table reads as that of `s`
(the same count and the same row at every slot, `TcpRowsEquiv`'s row half) and
whose witness is `cs`, the witness of `s`. -/
def RowsSameAt (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (s' : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg)) (h' : List LayerEv) : Prop :=
  TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs l' ∧ NotBeforeInv deviceMtu mem laws s' cs l' ∧ DueInv deviceMtu mem laws s' cs l'

/-- A state related to the grown log `l'` at the witness `cs` of `s`, whose row
table is that of `s` with one row's clock moved forward (`row.now ≤ x`). -/
def RowBumpAt (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (s' : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg)) (h' : List LayerEv) : Prop :=
  TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs l' ∧ NotBeforeInv deviceMtu mem laws s' cs l' ∧
    DueInv deviceMtu mem laws s' cs l' ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    ∃ (at_ : Usize) (row : conn.Conn Bf Rn) (x : U64), SlotSome mem s at_ row ∧
      row.now.val ≤ x.val ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some { row with now := x })

/-- `ArriveObl` from its form over `RowBumpAt`. -/
theorem ArriveOblOver.toArriveObl_of_rowBump {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key cookieKey deviceMtu (RowBumpAt mem laws config key cookieKey deviceMtu s cs) s l h now b) :
    TcpLayerTopAssembly.ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => hr.1) H

/-- The same row table reads the same. -/
theorem RowsKeptAt.toRowsSame {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (H : RowsKeptAt mem laws config key cookieKey deviceMtu s cs s' l' h') : RowsSameAt mem laws config key cookieKey deviceMtu s cs s' l' h' := by
  obtain ⟨rel, rows, reads, inv, notBefore, due⟩ := H
  exact ⟨rel, by rw [rows], fun _ => by rw [rows], reads, inv, notBefore, due⟩

end

#print axioms RowsKeptAt.toRowsSame
#print axioms ArriveOblOver.toArriveObl_of_rowBump
#print axioms heldThen_mono
#print axioms ArriveOblOver.mono
#print axioms ArriveOblOver.toArriveObl_of_rowsKept

end TcpLayerTopArriveOver
