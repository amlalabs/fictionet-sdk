import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.User.Helpers.TcpTopRelSnocHostRefusedWith
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataRfc
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUserHelpers

variable {cookieKey : Option TcpCookieKey}

theorem sndFlight_lt_half_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat < 2147483648 :=
  TcpProtoSpec.SendStream.sndFlight_lt_half_of_eventOk events selected

private theorem dataUser_ne_cong {Message : Type} {e : Entry Message} (he : IsDataUserEntry e)
    (t : Nat) (c : CongestionVars) : e ≠ .congestion t c := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    intro h <;> cases h

variable {M Bf Rn Rw Ow : Type}

theorem tcpTopRel_snoc_hostRefused
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (now now1 : U64) (q : HostQ)
    (err : fictionet_interface_streams.tcp.TcpError) (why : CallError)
    (out' : List U8) (nm : Nat)
    (hnow1 : now1.val = max (callTime now) s.clock.val)
    (herr : tcpErrorMatches err why)
    (hask_call : ∃ c, tcpReading.above (ups h) (.call q) = .call nm c)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrows_eq : (∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) ∨
      (∃ i0 row0, SlotSome mem s i0 row0 ∧ row0.state = .Closed ∧
        (∀ i, i ≠ i0 → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i0 =
          ok (some { row0 with now := if now1 > row0.now then now1 else row0.now })))
    (hhost_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev : CallsEv Msg := .hostRefused t (tcpReading.above (ups h) (.call q)) why
    TcpTopRel mem laws config key cookieKey s' (l ++ [ev])
      (h ++ [.above (.call q), .up (.answer (.Refused err, out'))]) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  intro r t ev
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  obtain ⟨rel, at_, on, -⟩ := tcpTopRel_snoc_hostRefused_with (hs'_ck := hs'_ck) (hs'_am := hs'_am) hrel hreads hrows hnb hdue now now1 q err why
    out' nm hnow1 herr hask_call hclk howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hrows_eq hhost_gen
  exact ⟨rel, at_, on⟩

#print axioms sndFlight_lt_half_of_eventOk
#print axioms tcpTopRel_snoc_hostRefused
end TcpLayerTopDataUserHelpers
