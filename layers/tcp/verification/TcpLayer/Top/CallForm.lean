import RfcFormTcpCalls
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Tier1
import TcpLayer.Effect.Tcp.HostWalks
/-! # The TCP layer in the call form

The top theorems of `layers/tcp` against `rfc/tcp` (`TcpProtoSpec.HostCalls.form`)
in the call form (`Machines.Calls.MeetsRfc`):

* `pads_nothing`: TCP's `header` asks for no padding (`Machines.Calls.PadsNothing`),
  which the whole-stack joins require of every layer above the link.
* `tcp_meets_rfc`: the translated TCP layer (`FictionetLayerTcp`) meets
  `TcpProtoSpec.HostCalls.form` in the call form (`Machines.Calls.MeetsRfc`) with
  bound `TcpProtoSpec.maxIpPayload`, from any valid initial state `s₀` with empty owed-reset queue
  and closed rows, for every lawful owed-reset arena and rows store.

Every map between the translated layer's items and `rfc/tcp`'s is expressed
through scoped notations so the elaborated statements of `pads_nothing` and
`tcp_meets_rfc` name zero package-local constants. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

/-! ## Padding -/

/-- TCP pads nothing: its `header` answers no header, so no least length. -/
theorem pads_nothing {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) :
    PadsNothing
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem)
      (fun _ => True) :=
  TcpLayerHost.pads_nothing mem

/-! ## Statement notations

Every conversion between the layer's translated types and `rfc/tcp`'s types is
defined as a scoped notation so that no constant from `layers/tcp/verification/`
appears in the elaborated type of `tcp_meets_rfc`. -/

set_option quotPrecheck false in
scoped notation:max "octsN " l:max =>
  (List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l)

set_option quotPrecheck false in
scoped notation:max "toAddrN " a:max =>
  (match (generalizing := false) a with
    | fictionet_core.addresses.Address.V4 x =>
        AddressesRoutes.Address.v4 (UScalar.bv (core.num.U32.from_be_bytes x))
    | fictionet_core.addresses.Address.V6 x =>
        AddressesRoutes.Address.v6 (UScalar.bv (core.num.U128.from_be_bytes x)) :
    AddressesRoutes.Address)

set_option quotPrecheck false in
scoped notation:max "ipRefusalN " f:max =>
  (match (generalizing := false) f with
    | fictionet_interface_datagrams.SendRefusal.Arguments =>
        StackBoundary.SendRefusal.arguments
    | fictionet_interface_datagrams.SendRefusal.NoRoute =>
        StackBoundary.SendRefusal.noRoute
    | fictionet_interface_datagrams.SendRefusal.TooLarge =>
        StackBoundary.SendRefusal.tooLarge
    | fictionet_interface_datagrams.SendRefusal.LocalNetwork =>
        StackBoundary.SendRefusal.localNetwork)

set_option quotPrecheck false in
scoped notation:max "erroredN " e:max =>
  (let hdrAt : Nat := if fictionet_interface_datagrams.Errored.start e = 0#u32 then 8 else 0
   let v6 : Bool :=
     decide (((fictionet_interface_datagrams.Errored.packet e).val.getD hdrAt 0#u8).val / 16 = 6)
   let src : TcpProtoSpec.Bytes :=
     if v6 then
       if hdrAt + 24 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octsN (((fictionet_interface_datagrams.Errored.packet e).val.drop (hdrAt + 8)).take 16)
       else List.replicate 16 0
     else
       if hdrAt + 16 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octsN (((fictionet_interface_datagrams.Errored.packet e).val.drop (hdrAt + 12)).take 4)
       else List.replicate 4 0
   let dst : TcpProtoSpec.Bytes :=
     if fictionet_interface_datagrams.Errored.start e = 0#u32 then src
     else if v6 then
       if 40 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octsN (((fictionet_interface_datagrams.Errored.packet e).val.drop 24).take 16)
       else List.replicate 16 0
     else
       if 20 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octsN (((fictionet_interface_datagrams.Errored.packet e).val.drop 16).take 4)
       else List.replicate 4 0
   let sd : Option TcpProtoSpec.Bytes :=
     match fictionet_interface_datagrams.Errored.specific e with
     | .Destination => some dst
     | .Own4 a => some (octsN a.val)
     | .Unknown | .Acquiring => none
   let hdr : TcpProtoSpec.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val ≤
         (fictionet_interface_datagrams.Errored.packet e).length then
       octsN ((fictionet_interface_datagrams.Errored.packet e).val.slice 0
         (fictionet_interface_datagrams.Errored.start e).val)
     else []
   let bytes : TcpProtoSpec.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val ≤
          (fictionet_interface_datagrams.Errored.end e).val ∧
        (fictionet_interface_datagrams.Errored.end e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octsN ((fictionet_interface_datagrams.Errored.packet e).val.slice
         (fictionet_interface_datagrams.Errored.start e).val
         (fictionet_interface_datagrams.Errored.end e).val)
     else []
   let orig : TcpProtoSpec.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val + 8 ≤
          (fictionet_interface_datagrams.Errored.upper e).val ∧
        (fictionet_interface_datagrams.Errored.upper e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octsN ((fictionet_interface_datagrams.Errored.packet e).val.slice
         ((fictionet_interface_datagrams.Errored.start e).val + 8)
         (fictionet_interface_datagrams.Errored.upper e).val)
     else []
   let quoted : TcpProtoSpec.Bytes :=
     if (fictionet_interface_datagrams.Errored.upper e).val ≤
          (fictionet_interface_datagrams.Errored.end e).val ∧
        (fictionet_interface_datagrams.Errored.end e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octsN ((fictionet_interface_datagrams.Errored.packet e).val.slice
         (fictionet_interface_datagrams.Errored.upper e).val
         (fictionet_interface_datagrams.Errored.end e).val)
     else []
   let msg : fictionet_interface_datagrams.IcmpMessage :=
     { kind := (fictionet_interface_datagrams.Errored.packet e).val.getD
         (fictionet_interface_datagrams.Errored.start e).val 0#u8
       code := (fictionet_interface_datagrams.Errored.packet e).val.getD
         ((fictionet_interface_datagrams.Errored.start e).val + 1) 0#u8
       rest := Std.Array.make 4#usize [
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 4) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 5) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 6) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 7) 0#u8 ] }
   ({ control :=
        { ipv6 := v6
          source := src
          destination := dst
          hopLimit := (fictionet_interface_datagrams.Errored.hop_limit e).val
          fragmentHeader := fictionet_interface_datagrams.Errored.fragment_header e
          header := hdr
          specDest := sd
          bytes := bytes }
      protocol := (fictionet_interface_datagrams.Errored.protocol e).val
      originalHeader := orig
      quoted := quoted
      message := msg } : TcpProtoSpec.IcmpError fictionet_interface_datagrams.IcmpMessage))

set_option quotPrecheck false in
scoped notation:max "tcpReadingN" =>
  ({ below := fun _ b =>
       match b with
       | .never f => TcpProtoSpec.HostCalls.CallsBelow.sendError (ipRefusalN f)
       | .record (.Upward (.Transport _ dg)) =>
           let p : List U8 := (fictionet_interface_datagrams.Datagram.packet dg).val
           let v6 : Bool := decide ((p.headD 0#u8).val / 16 = 6)
           let src : AddressesRoutes.Address :=
             if v6 then
               AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
                 (if 24 ≤ p.length then ((p.drop 8).take 16).map UScalar.bv
                  else List.replicate 16 0#8)).toNat)
             else
               AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
                 (if 16 ≤ p.length then ((p.drop 12).take 4).map UScalar.bv
                  else List.replicate 4 0#8)).toNat)
           let dst : AddressesRoutes.Address :=
             if v6 then
               AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
                 (if 40 ≤ p.length then ((p.drop 24).take 16).map UScalar.bv
                  else List.replicate 16 0#8)).toNat)
             else
               AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
                 (if 20 ≤ p.length then ((p.drop 16).take 4).map UScalar.bv
                  else List.replicate 4 0#8)).toNat)
           let bs : TcpProtoSpec.Bytes :=
             if (fictionet_interface_datagrams.Datagram.start dg).val ≤
                  (fictionet_interface_datagrams.Datagram.end dg).val ∧
                (fictionet_interface_datagrams.Datagram.end dg).val ≤ p.length then
               octsN (p.slice
                 (fictionet_interface_datagrams.Datagram.start dg).val
                 (fictionet_interface_datagrams.Datagram.end dg).val)
             else []
           let net : TcpProtoSpec.Network :=
             match src, dst with
             | .v4 s, .v4 d => TcpProtoSpec.Network.ipv4 d s
             | .v6 s, .v6 d => TcpProtoSpec.Network.ipv6 d s
             | _, _ => TcpProtoSpec.Network.ipv4 0#32 0#32
           let bcast : Bool :=
             fictionet_interface_datagrams.Datagram.directed_broadcast dg ||
             (match fictionet_interface_datagrams.Datagram.link dg with
              | .Unicast => false
              | _ => true) ||
             TcpProtoSpec.Network.localGroup net
           let srcValid : Bool :=
             !fictionet_interface_datagrams.Datagram.source_directed_broadcast dg &&
             !fictionet_interface_datagrams.Datagram.source_anycast dg &&
             !TcpProtoSpec.Network.remoteGroup net
           let ce : Bool :=
             if p.length < 2 then false
             else if (p.getD 0 0#u8).val / 16 = 6 then
               ((((p.getD 0 0#u8).val % 16 * 16 +
                 (p.getD 1 0#u8).val / 16) % 4) == 3)
             else
               (((p.getD 1 0#u8).val % 4) == 3)
           TcpProtoSpec.HostCalls.CallsBelow.host
             (TcpProtoSpec.HostForm.Below.segment src dst
               { bytes := bs
                 facts :=
                   { segment := ()
                     broadcastDestination := bcast
                     sourceValid := srcValid
                     sourceUnspecified := TcpProtoSpec.unspecifiedSource src
                     more := false
                     ce := ce
                     returnRoute := none }
                 ip := { localAddress := dst, ipOptions := [] } })
       | .record (.Upward (.Error _ e)) =>
           TcpProtoSpec.HostCalls.CallsBelow.icmp (erroredN e)
       | .record (.ProbeDue _ pn) =>
           TcpProtoSpec.HostCalls.CallsBelow.pathNotice
             (toAddrN (fictionet_interface_datagrams.PathNotice.source pn))
             (toAddrN (fictionet_interface_datagrams.PathNotice.destination pn))
             (fictionet_interface_datagrams.PathNotice.tos pn).val
             (fictionet_interface_datagrams.PathNotice.mtu pn).val
     above := fun _ w =>
       match w with
       | .unit rq _ => nomatch rq
       | .request rq => nomatch rq
       | .call q => q.elim
       | .refusal _ => TcpProtoSpec.HostForm.Above.call 0 TcpProtoSpec.UserAsk.abort
     up := fun _ _ => False
     down := fun d o =>
       match d, o with
       | .unit rq octets, .reply src dst bs =>
           toAddrN (fictionet_interface_datagrams.IpSend.source rq) = src ∧
           toAddrN (fictionet_interface_datagrams.IpSend.destination rq) = dst ∧
           fictionet_interface_datagrams.IpSend.protocol rq = 6#u8 ∧
           (fictionet_interface_datagrams.IpSend.payload rq).val = octets.length ∧
           octsN octets = bs
       | .request rq, .reply src dst bs =>
           toAddrN (fictionet_interface_datagrams.IpSend.source rq) = src ∧
           toAddrN (fictionet_interface_datagrams.IpSend.destination rq) = dst ∧
           fictionet_interface_datagrams.IpSend.protocol rq = 6#u8 ∧
           (fictionet_interface_datagrams.IpSend.payload rq).val = bs.length
       | _, _ => False } :
    Reading
      (TcpProtoSpec.HostCalls.CallsBelow fictionet_interface_datagrams.IcmpMessage)
      TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above
      TcpProtoSpec.HostForm.Down
      (Took
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_datagrams.SendRefusal)
      (Told
        (fictionet_interface_streams.Notice
          fictionet_interface_streams.tcp.TcpRowReport
          fictionet_interface_streams.tcp.TcpError)
        Empty
        fictionet_interface_datagrams.SendRefusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError Empty)
      (Item
        (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))))

set_option quotPrecheck false in
scoped notation:max "tcpBackN" =>
  (fun (pu : fictionet_interface_datagrams.PortUnreachable
         (fictionet_interface_datagrams.Datagram (Slice U8)))
       (b : fictionet_interface_datagrams.Up
         (fictionet_interface_datagrams.Datagram (Slice U8))
         (fictionet_interface_datagrams.Errored (Slice U8))) =>
    ∃ proto, b = fictionet_interface_datagrams.Up.Upward
      (fictionet_interface_datagrams.Upward.Transport proto pu.datagram))

set_option quotPrecheck false in
scoped notation:max "lawfulOwedN " mem:max =>
  (∃ view : _ → Slice Owed,
    (∀ o, (memory.Memory.coreconvertAsRefSelf_OwedSliceOwedInst mem).as_ref o = ok (view o)) ∧
    (∀ o, ∃ back, (memory.Memory.coreconvertAsMutSelf_OwedSliceOwedInst mem).as_mut o =
        ok (view o, back) ∧
      ∀ x : Slice Owed, x.length = (view o).length → view (back x) = x))

set_option quotPrecheck false in
scoped notation:max "rowsOkN " r:max =>
  ((∀ t i, ∃ o back, fictionet_core.layer.Rows.row r t i = ok o ∧
      fictionet_core.layer.Rows.row_mut r t i = ok (o, back)) ∧
   (∀ t i s back, fictionet_core.layer.Rows.row_mut r t i = ok (some s, back) → ∀ s',
      fictionet_core.layer.Rows.count r (back (some s')) = fictionet_core.layer.Rows.count r t ∧
      ∀ j, fictionet_core.layer.Rows.row r (back (some s')) j =
        if j = i then ok (some s') else fictionet_core.layer.Rows.row r t j) ∧
   (∀ t n i, fictionet_core.layer.Rows.count r t = ok n → n.val ≤ i.val →
      fictionet_core.layer.Rows.row r t i = ok none) ∧
   (∀ t i back, fictionet_core.layer.Rows.row_mut r t i = ok (none, back) → back none = t))

/-! ## Private proof helpers -/

private abbrev Msg := fictionet_interface_datagrams.IcmpMessage
private abbrev Bl :=
  fictionet_interface_datagrams.Up
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))
private abbrev Ab :=
  fictionet_interface_streams.Notice
    fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError
private abbrev Rf :=
  fictionet_interface_datagrams.PortUnreachable
    (fictionet_interface_datagrams.Datagram (Slice U8))
private abbrev Ur := fictionet_interface_streams.tcp.TcpError
private abbrev Rd := fictionet_interface_datagrams.IpSend U32 Unit
private abbrev Nr := fictionet_interface_datagrams.SendRefusal

private def netOf : fictionet_proto_tcp.segment.Network → TcpProtoSpec.Network
  | .V4 s d => .ipv4 s.bv d.bv
  | .V6 s d => .ipv6 s.bv d.bv

private def netSwap : TcpProtoSpec.Network → TcpProtoSpec.Network
  | .ipv4 s d => .ipv4 d s
  | .ipv6 s d => .ipv6 d s

private def localAddrOf : fictionet_proto_tcp.segment.Network → AddressesRoutes.Address
  | .V4 l _ => .v4 l.bv
  | .V6 l _ => .v6 l.bv

private def remoteAddrOf : fictionet_proto_tcp.segment.Network → AddressesRoutes.Address
  | .V4 _ r => .v4 r.bv
  | .V6 _ r => .v6 r.bv

/-! ### Checksum & `Received` symmetry under swapping endpoints -/

private theorem words16_append_even : ∀ (a b : TcpProtoSpec.Bytes), a.length % 2 = 0 →
    TcpProtoSpec.words16 (a ++ b) = TcpProtoSpec.words16 a ++ TcpProtoSpec.words16 b
  | [], b, _ => by simp [TcpProtoSpec.words16]
  | [_], _, h => by simp at h
  | x :: y :: rest, b, h => by
    simp only [List.cons_append, TcpProtoSpec.words16]
    congr 1
    exact words16_append_even rest b (by simp at h; omega)

private theorem beBytes_length : ∀ (n x : Nat), (TcpProtoSpec.beBytes n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [TcpProtoSpec.beBytes, beBytes_length n]

private theorem onesAdd_lt {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    TcpProtoSpec.onesAdd a b < 65536 := by
  unfold TcpProtoSpec.onesAdd
  dsimp only
  split <;> omega

private theorem onesAdd_comm (a b : Nat) :
    TcpProtoSpec.onesAdd a b = TcpProtoSpec.onesAdd b a := by
  unfold TcpProtoSpec.onesAdd
  simp only [Nat.add_comm]

private theorem onesAdd_assoc {a b c : Nat} (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) :
    TcpProtoSpec.onesAdd (TcpProtoSpec.onesAdd a b) c =
      TcpProtoSpec.onesAdd a (TcpProtoSpec.onesAdd b c) := by
  unfold TcpProtoSpec.onesAdd
  dsimp only
  split <;> split <;> split <;> split <;> omega

private theorem onesAdd_zero_left {a : Nat} (ha : a < 65536) :
    TcpProtoSpec.onesAdd 0 a = a := by
  unfold TcpProtoSpec.onesAdd
  simp [ha]

private theorem words16_lt : ∀ (bs : TcpProtoSpec.Bytes) (w : Nat),
    w ∈ TcpProtoSpec.words16 bs → w < 65536
  | [], _, h => by simp [TcpProtoSpec.words16] at h
  | [x], w, h => by
    simp only [TcpProtoSpec.words16, List.mem_singleton] at h
    subst h
    have := x.toNat_lt
    omega
  | x :: y :: rest, w, h => by
    simp only [TcpProtoSpec.words16, List.mem_cons] at h
    rcases h with rfl | hr
    · have := x.toNat_lt; have := y.toNat_lt; omega
    · exact words16_lt rest w hr

private theorem foldl_onesAdd_lt : ∀ (ws : List Nat) (acc : Nat),
    acc < 65536 → (∀ w ∈ ws, w < 65536) → ws.foldl TcpProtoSpec.onesAdd acc < 65536
  | [], _, ha, _ => ha
  | w :: ws, _, ha, hws =>
    foldl_onesAdd_lt ws _ (onesAdd_lt ha (hws w List.mem_cons_self))
      (fun x hx => hws x (List.mem_cons_of_mem _ hx))

private theorem foldl_onesAdd_init : ∀ (ws : List Nat) (acc : Nat),
    acc < 65536 → (∀ w ∈ ws, w < 65536) →
    ws.foldl TcpProtoSpec.onesAdd acc = TcpProtoSpec.onesAdd acc (ws.foldl TcpProtoSpec.onesAdd 0)
  | [], acc, ha, _ => by
    simp only [List.foldl_nil]
    rw [onesAdd_comm, onesAdd_zero_left ha]
  | w :: ws, acc, ha, hws => by
    have hw := hws w List.mem_cons_self
    have hrest : ∀ x ∈ ws, x < 65536 := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    rw [foldl_onesAdd_init ws (TcpProtoSpec.onesAdd acc w) (onesAdd_lt ha hw) hrest,
      foldl_onesAdd_init ws (TcpProtoSpec.onesAdd 0 w) (onesAdd_lt (by omega) hw) hrest,
      onesAdd_zero_left hw,
      onesAdd_assoc ha hw (foldl_onesAdd_lt ws 0 (by omega) hrest)]

private theorem onesSum_append (xs ys : List Nat) (hxs : ∀ w ∈ xs, w < 65536)
    (hys : ∀ w ∈ ys, w < 65536) :
    TcpProtoSpec.onesSum (xs ++ ys) =
      TcpProtoSpec.onesAdd (TcpProtoSpec.onesSum xs) (TcpProtoSpec.onesSum ys) := by
  unfold TcpProtoSpec.onesSum
  rw [List.foldl_append]
  exact foldl_onesAdd_init ys _ (foldl_onesAdd_lt xs 0 (by omega) hxs) hys

private theorem onesSum_lt (ws : List Nat) (hws : ∀ w ∈ ws, w < 65536) :
    TcpProtoSpec.onesSum ws < 65536 :=
  foldl_onesAdd_lt ws 0 (by omega) hws

private theorem pseudoHeader_onesSum_swap (net : TcpProtoSpec.Network) (len : Nat) :
    TcpProtoSpec.onesSum (TcpProtoSpec.words16 (TcpProtoSpec.pseudoHeader (netSwap net) len)) =
      TcpProtoSpec.onesSum (TcpProtoSpec.words16 (TcpProtoSpec.pseudoHeader net len)) := by
  cases net with
  | ipv4 s d =>
    simp only [netSwap, TcpProtoSpec.pseudoHeader, List.append_assoc]
    have h4s : (TcpProtoSpec.beBytes 4 s.toNat).length % 2 = 0 := by simp [beBytes_length]
    have h4d : (TcpProtoSpec.beBytes 4 d.toNat).length % 2 = 0 := by simp [beBytes_length]
    rw [words16_append_even _ _ h4d, words16_append_even _ _ h4s,
      words16_append_even _ _ h4s, words16_append_even _ _ h4d]
    rw [onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _),
      onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _)]
    have h1 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 d.toNat))
    have h2 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 s.toNat))
    have h3 := onesSum_lt _ (words16_lt ([0, TcpProtoSpec.protocolTcp] ++ TcpProtoSpec.beBytes 2 len))
    rw [← onesAdd_assoc h1 h2 h3, ← onesAdd_assoc h2 h1 h3, onesAdd_comm (TcpProtoSpec.onesSum _)]
  | ipv6 s d =>
    simp only [netSwap, TcpProtoSpec.pseudoHeader, List.append_assoc]
    have h16s : (TcpProtoSpec.beBytes 16 s.toNat).length % 2 = 0 := by simp [beBytes_length]
    have h16d : (TcpProtoSpec.beBytes 16 d.toNat).length % 2 = 0 := by simp [beBytes_length]
    rw [words16_append_even _ _ h16d, words16_append_even _ _ h16s,
      words16_append_even _ _ h16s, words16_append_even _ _ h16d]
    rw [onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _),
      onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _)]
    have h1 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 16 d.toNat))
    have h2 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 16 s.toNat))
    have h3 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 len ++ [0, 0, 0, TcpProtoSpec.protocolTcp]))
    rw [← onesAdd_assoc h1 h2 h3, ← onesAdd_assoc h2 h1 h3, onesAdd_comm (TcpProtoSpec.onesSum _)]

private theorem pseudoHeader_even (net : TcpProtoSpec.Network) (len : Nat) :
    (TcpProtoSpec.pseudoHeader net len).length % 2 = 0 := by
  cases net <;> simp [TcpProtoSpec.pseudoHeader, beBytes_length]

private theorem computedChecksum_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes) :
    TcpProtoSpec.computedChecksum (netSwap net) bs = TcpProtoSpec.computedChecksum net bs := by
  unfold TcpProtoSpec.computedChecksum
  rw [words16_append_even _ _ (pseudoHeader_even _ _),
    words16_append_even _ _ (pseudoHeader_even _ _),
    onesSum_append _ _ (words16_lt _) (words16_lt _),
    onesSum_append _ _ (words16_lt _) (words16_lt _),
    pseudoHeader_onesSum_swap]

private theorem checksumOk_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes) :
    TcpProtoSpec.checksumOk (netSwap net) bs = TcpProtoSpec.checksumOk net bs := by
  unfold TcpProtoSpec.checksumOk
  rw [computedChecksum_swap]

private theorem maxSegmentLen_swap (net : TcpProtoSpec.Network) :
    TcpProtoSpec.maxSegmentLen (netSwap net) = TcpProtoSpec.maxSegmentLen net := by
  cases net <;> rfl

private theorem hasError_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (e : TcpProtoSpec.DecodeError) :
    TcpProtoSpec.HasError net bs e → TcpProtoSpec.HasError (netSwap net) bs e := by
  cases e <;>
    simp [TcpProtoSpec.HasError, maxSegmentLen_swap, checksumOk_swap]

private theorem received_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (out : TcpProtoSpec.RxOutcome) :
    TcpProtoSpec.Received net bs out → TcpProtoSpec.Received (netSwap net) bs out := by
  cases out with
  | accept seg =>
    simp only [TcpProtoSpec.Received, maxSegmentLen_swap, checksumOk_swap]
    exact id
  | drop e => exact hasError_swap net bs e
  | reset e => rintro ⟨hk, he⟩; exact ⟨hk, hasError_swap net bs e he⟩

/-! ### Totality of datagram and ICMP slice helpers -/

private theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
  rw [Usize.max_def]
  simp only [UScalar.max]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h]

private theorem usize_max_ge_40 : 40 ≤ Usize.max := by
  rw [Usize.max_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]

private theorem list_get0_headD {α : Type} (l : List α) (d : α) (h : 0 < l.length) :
    l[0] = l.headD d := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

private theorem octet_zero_spec (p : Slice U8) :
    fictionet_interface_datagrams.octet p 0#usize = ok (p.val.headD 0#u8) := by
  unfold fictionet_interface_datagrams.octet
  by_cases h : 0#usize < Slice.len p
  · simp only [h, ↓reduceIte]
    have hlt : 0 < p.val.length := by simpa [Slice.len_val, Slice.length] using h
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec p 0#usize (by simpa [Slice.length] using hlt))
    rw [hb, hbv]
    congr 1
    simpa using list_get0_headD p.val 0#u8 hlt
  · simp only [h, ↓reduceIte]
    have h0 : p.val.length = 0 := by
      have : ¬ 0 < p.val.length := by simpa [Slice.len_val, Slice.length] using h
      omega
    cases hv : p.val with
    | nil => rfl
    | cons x xs => simp [hv] at h0

private theorem four_spec (p : Slice U8) (at' : Usize) (hbound : at'.val + 4 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.four p at' = ok a ∧
      a.val = if at'.val + 4 ≤ p.val.length then (p.val.drop at'.val).take 4 else List.replicate 4 0#u8 := by
  unfold fictionet_interface_datagrams.four
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 4#usize) (by rw [usize_max_eq]; simp; omega))
  rw [hi, bind_ok]
  by_cases hgt : i > Slice.len p
  · simp only [hgt, ↓reduceIte]
    have hnot : ¬ at'.val + 4 ≤ p.val.length := by
      have : p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    refine ⟨_, rfl, ?_⟩
    simp [hnot, Std.Array.repeat]
  · simp only [hgt, ↓reduceIte]
    have hle : at'.val + 4 ≤ p.val.length := by
      have : ¬ p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Slice.index_usize_spec p at' (by simp [Slice.length]; omega))
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by rw [usize_max_eq]; simp; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Slice.index_usize_spec p i3 (by simp [Slice.length] at hi3v ⊢; omega))
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 2#usize) (by rw [usize_max_eq]; simp; omega))
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Slice.index_usize_spec p i5 (by simp [Slice.length] at hi5v ⊢; omega))
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 3#usize) (by rw [usize_max_eq]; simp; omega))
    obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (Slice.index_usize_spec p i7 (by simp [Slice.length] at hi7v ⊢; omega))
    simp only [hi2, hi3, hi4, hi5, hi6, hi7, hi8, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [hle, ↓reduceIte, Std.Array.make_val]
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk4 : k < 4 := by simpa using hk1
      have hdrop : ((p.val.drop at'.val).take 4)[k] = p.val[at'.val + k]'(by omega) := by
        simp [List.getElem_take, List.getElem_drop]
      rw [hdrop]
      rcases k with _ | _ | _ | _ | k
      · simp [hi2v]
      · simp [hi4v, hi3v]
      · simp [hi6v, hi5v]
      · simp [hi8v, hi7v]
      · omega

private theorem sixteen_loop_spec (p : Slice U8) (at' : Usize) (hle : at'.val + 16 ≤ p.val.length)
    (hbound : at'.val + 16 ≤ Usize.max) :
    ∀ (k : Nat) (out : Std.Array U8 16#usize) (i : Usize) (hi_le : i.val ≤ 16), 16 - i.val ≤ k →
      (∀ j (hj : j < i.val), out.val[j]'(by have hp := out.property; simp only [UScalar.ofNatCore_val_eq] at hp; omega) =
        p.val[at'.val + j]'(by omega)) →
      ∃ res, fictionet_interface_datagrams.sixteen_loop p at' out i = ok res ∧
        ∀ j (hj : j < 16), res.val[j]'(by have hp := res.property; simp only [UScalar.ofNatCore_val_eq] at hp; omega) =
          p.val[at'.val + j]'(by omega)
  | 0, out, i, hi_le, hk, hinv => by
    unfold fictionet_interface_datagrams.sixteen_loop
    have hge : ¬ i < 16#usize := by intro h; have : i.val < 16 := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨out, rfl, fun j hj => hinv j (by omega)⟩
  | k + 1, out, i, hi_le, hk, hinv => by
    unfold fictionet_interface_datagrams.sixteen_loop
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 16 := hlt
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := i) (by rw [usize_max_eq]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Slice.index_usize_spec p i1 (by simp [Slice.length]; omega))
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Std.Array.update_spec out i i2 (by simpa using hiv))
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by rw [usize_max_eq]; have := usize_max_ge_40; simp; omega))
      simp only [hi1, hi2, ha, hi3, bind_ok]
      refine sixteen_loop_spec p at' hle hbound k a i3 (by simp at hi3v; omega) (by simp at hi3v; omega) (fun j hj => ?_)
      simp only [hav]
      by_cases hji : j = i.val
      · subst hji; simp [hi2v, hi1v]
      · simp [List.getElem_set_ne (Ne.symm hji)]
        exact hinv j (by simp at hi3v; omega)
    · simp only [hlt, ↓reduceIte]
      have hge : 16 ≤ i.val := by have : ¬ i.val < 16 := hlt; omega
      exact ⟨out, rfl, fun j hj => hinv j (by omega)⟩

private theorem sixteen_spec (p : Slice U8) (at' : Usize) (hbound : at'.val + 16 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.sixteen p at' = ok a ∧
      a.val = if at'.val + 16 ≤ p.val.length then (p.val.drop at'.val).take 16 else List.replicate 16 0#u8 := by
  unfold fictionet_interface_datagrams.sixteen
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 16#usize) (by rw [usize_max_eq]; simp; omega))
  rw [hi, bind_ok]
  by_cases hgt : i > Slice.len p
  · simp only [hgt, ↓reduceIte]
    have hnot : ¬ at'.val + 16 ≤ p.val.length := by
      have : p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    refine ⟨_, rfl, ?_⟩
    simp [hnot, Std.Array.repeat]
  · simp only [hgt, ↓reduceIte]
    have hle : at'.val + 16 ≤ p.val.length := by
      have : ¬ p.val.length < i.val := by simpa [Slice.len_val, Slice.length] using hgt
      simp at hiv; omega
    obtain ⟨res, hres, hget⟩ := sixteen_loop_spec p at' hle hbound 16 _ 0#usize (by simp) (by simp)
      (fun j hj => by simp at hj)
    refine ⟨res, hres, ?_⟩
    simp only [hle, ↓reduceIte]
    apply List.ext_getElem
    · have hp := res.property; simp only [UScalar.ofNatCore_val_eq] at hp; simp [hp]; omega
    · intro j hj1 hj2
      have hj16 : j < 16 := by have hp := res.property; simp only [UScalar.ofNatCore_val_eq] at hp; omega
      rw [hget j hj16, List.getElem_take, List.getElem_drop]

private theorem within_spec (p : Slice U8) (start «end» : Usize) :
    ∃ s, fictionet_interface_datagrams.within p start «end» = ok s ∧
      s.val = if start.val ≤ «end».val ∧ «end».val ≤ p.val.length then
        p.val.slice start.val «end».val else [] := by
  unfold fictionet_interface_datagrams.within
  cases hc : ((start > «end») || («end» > Slice.len p)) with
  | true =>
    simp only [hc, ↓reduceIte]
    obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize } p (by simp))
    have hnot : ¬ (start.val ≤ «end».val ∧ «end».val ≤ p.val.length) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      rintro ⟨h1, h2⟩
      rcases hc with hlt | hlt
      · have : «end».val < start.val := hlt; omega
      · have : (Slice.len p).val < «end».val := hlt; rw [Slice.len_val] at this; simp [Slice.length] at this; omega
    refine ⟨s, hs, ?_⟩
    simp [hnot, hsv, List.slice]
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
    have h1 : start.val ≤ «end».val := by
      have := hc.1; change ¬ «end».val < start.val at this; omega
    have h2 : «end».val ≤ p.val.length := by
      have := hc.2; change ¬ (Slice.len p).val < «end».val at this
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := start, «end» := «end» }
        p h1 (by simpa [Slice.length] using h2))
    refine ⟨s, hs, ?_⟩
    simp [h1, h2, hsv]

private theorem u32_from_be_bv (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).bv =
      BitVec.ofNat 32 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem u128_from_be_bv (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).bv =
      BitVec.ofNat 128 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem dg_addresses_ok (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst net,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      (toAddrN src) = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      (toAddrN dst) = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
    fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header
  rw [octet_zero_spec d.packet, bind_ok]
  obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (d.packet.val.headD 0#u8) 4#i32 (by decide) (by decide))
  rw [hi1, bind_ok]
  have hi1_div : i1.val = (d.packet.val.headD 0#u8).val / 16 := by
    rw [hi1v, Nat.shiftRight_eq_div_pow]; rfl
  have h40 := usize_max_ge_40
  have hzero_map : ∀ k, (List.replicate k (0#u8 : U8)).map UScalar.bv = List.replicate k 0#8 := by
    intro k; simp [List.map_replicate]
  by_cases h6 : i1 = 6#u8
  · have hdiv6 : (d.packet.val.headD 0#u8).val / 16 = 6 := by rw [← hi1_div, h6]; rfl
    simp only [h6, ↓reduceIte, hdiv6, decide_true]
    obtain ⟨a, ha, hav⟩ := sixteen_spec d.packet 8#usize (by simp; omega)
    obtain ⟨a1, ha1, ha1v⟩ := sixteen_spec d.packet 24#usize (by simp; omega)
    rw [ha, bind_ok, ha1, bind_ok]
    refine ⟨.V6 a, .V6 a1, .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes a1),
      by simp [bind_ok], by simp [network_of, lift], ?_, ?_, Or.inr ⟨a, a1, rfl, rfl, rfl⟩⟩
    · have hmap : a.val.map UScalar.bv =
          if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [hav]; by_cases hlen : 24 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
    · have hmap : a1.val.map UScalar.bv =
          if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [ha1v]; by_cases hlen : 40 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
  · have hndiv6 : (d.packet.val.headD 0#u8).val / 16 ≠ 6 := fun e =>
      h6 (UScalar.eq_of_val_eq (by rw [hi1_div, e]; rfl))
    simp only [h6, ↓reduceIte, hndiv6, decide_false, Bool.false_eq_true]
    obtain ⟨a, ha, hav⟩ := four_spec d.packet 12#usize (by simp; omega)
    obtain ⟨a1, ha1, ha1v⟩ := four_spec d.packet 16#usize (by simp; omega)
    rw [ha, bind_ok, ha1, bind_ok]
    refine ⟨.V4 a, .V4 a1, .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes a1),
      by simp [bind_ok], by simp [network_of, lift], ?_, ?_, Or.inl ⟨a, a1, rfl, rfl, rfl⟩⟩
    · have hmap : a.val.map UScalar.bv =
          if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [hav]; by_cases hlen : 16 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap
    · have hmap : a1.val.map UScalar.bv =
          if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [ha1v]; by_cases hlen : 20 ≤ d.packet.val.length <;> simp [hlen, hzero_map]
      simp only [u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap

private theorem dg_datagram_ok (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ s, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok s ∧
      s.val = if d.start.val ≤ d.end.val ∧ d.end.val ≤ d.packet.val.length then
        d.packet.val.slice d.start.val d.end.val else [] := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
  simp only [lift, bind_ok]
  have hcast : ∀ x : U32, (UScalar.cast .Usize x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]
    have hx := x.hBounds
    rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h] at hx ⊢; try omega)
  obtain ⟨s, hs, hsv⟩ := within_spec d.packet (UScalar.cast .Usize d.start) (UScalar.cast .Usize d.end)
  rw [hcast, hcast] at hsv
  exact ⟨s, hs, hsv⟩

private theorem ce_of_ok (network : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ b, ce_of network d = ok b := by
  unfold ce_of
  by_cases hlt : Slice.len d.packet < 2#usize
  · simp only [hlt, ↓reduceIte]; exact ⟨false, rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ≤ d.packet.val.length := by
      have : ¬ (Slice.len d.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    cases network with
    | V4 _ _ =>
      obtain ⟨tos, htos, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      rw [htos, bind_ok]
      simp only [lift, bind_ok]
      exact ⟨_, rfl⟩
    | V6 _ _ =>
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 0#usize (by simp [Slice.length]; omega))
      obtain ⟨i3, hi3, -⟩ := ok_of_spec
        (U8.ShiftLeft_IScalar_spec (i1 &&& 15#u8) 4#i32 (by decide) (by decide))
      obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i4 4#i32 (by decide) (by decide))
      rw [hi1, bind_ok]
      simp only [lift, bind_ok]
      rw [hi3, bind_ok, hi4, bind_ok, hi5, bind_ok]
      exact ⟨_, rfl⟩

private theorem quoted_ends_loop_ok (orig : Slice U8) (h40 : 40 ≤ orig.length) :
    ∀ (k : Nat) (s d : Std.Array U8 16#usize) (at' : Usize), 16 - at'.val ≤ k →
      ∃ res, quoted_ends_loop orig s d at' = ok res
  | 0, s, d, at', hk => by
    unfold quoted_ends_loop
    have hge : ¬ at' < 16#usize := by intro h; have : at'.val < 16 := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨(s, d), rfl⟩
  | k + 1, s, d, at', hk => by
    unfold quoted_ends_loop
    have hm := usize_max_ge_40
    by_cases hlt : at' < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < 16 := hlt
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := at') (by rw [usize_max_eq]; simp; omega))
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (Slice.index_usize_spec orig i (by simp at hiv; omega))
      obtain ⟨a, ha, -⟩ := ok_of_spec (Std.Array.update_spec s at' i1 (by simpa using hat))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := 24#usize) (y := at') (by rw [usize_max_eq]; simp; omega))
      obtain ⟨i3, hi3, -⟩ := ok_of_spec (Slice.index_usize_spec orig i2 (by simp at hi2v; omega))
      obtain ⟨a1, ha1, -⟩ := ok_of_spec (Std.Array.update_spec d at' i3 (by simpa using hat))
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by rw [usize_max_eq]; simp; omega))
      simp only [hi, hi1, ha, hi2, hi3, ha1, hat1, bind_ok]
      exact quoted_ends_loop_ok orig h40 k a a1 at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]
      exact ⟨(s, d), rfl⟩

private theorem quoted_ends_ok (orig : Slice U8) :
    ∃ o, quoted_ends orig = ok o ∧
      ∀ src dst, o = some (src, dst) → ∃ net, network_of src dst = ok (some net) := by
  unfold quoted_ends
  by_cases hemp : orig.length = 0
  · have hb : core.slice.Slice.is_empty orig = ok true := by
      unfold core.slice.Slice.is_empty
      simp [List.isEmpty_iff_length_eq_zero, Slice.length] at hemp ⊢
      exact hemp
    rw [hb, bind_ok]
    exact ⟨none, by simp, fun _ _ h => by cases h⟩
  · have hb : core.slice.Slice.is_empty orig = ok false := by
      unfold core.slice.Slice.is_empty
      simp only [ok.injEq, decide_eq_false_iff_not]
      intro hnil
      apply hemp
      simp [Slice.length, hnil]
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hi, -⟩ := ok_of_spec (Slice.index_usize_spec orig 0#usize
      (by have : 0 < orig.length := Nat.pos_of_ne_zero hemp; simpa using this))
    obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i 4#i32 (by decide) (by decide))
    rw [hi, bind_ok, hi1, bind_ok]
    by_cases h6 : i1 = 6#u8
    · simp only [h6, ↓reduceIte]
      by_cases h40 : Slice.len orig < 40#usize
      · simp only [h40, ↓reduceIte]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · simp only [h40, ↓reduceIte]
        have hge : 40 ≤ orig.length := by
          have : ¬ (Slice.len orig).val < 40 := h40
          rw [Slice.len_val] at this; omega
        obtain ⟨⟨s1, d1⟩, hloop⟩ := quoted_ends_loop_ok orig hge 16 _ _ 0#usize (by simp)
        rw [hloop, bind_ok]
        exact ⟨some (.V6 s1, .V6 d1), rfl, fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V6 (core.num.U128.from_be_bytes s1) (core.num.U128.from_be_bytes d1),
            by simp [network_of, lift]⟩⟩
    · simp only [h6, ↓reduceIte]
      by_cases h20 : Slice.len orig < 20#usize
      · simp only [h20, ↓reduceIte]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · simp only [h20, ↓reduceIte]
        have hge : 20 ≤ orig.length := by
          have : ¬ (Slice.len orig).val < 20 := h20
          rw [Slice.len_val] at this; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec (Slice.index_usize_spec orig 12#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec orig 13#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i5, hi5, -⟩ := ok_of_spec (Slice.index_usize_spec orig 14#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i6, hi6, -⟩ := ok_of_spec (Slice.index_usize_spec orig 15#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i7, hi7, -⟩ := ok_of_spec (Slice.index_usize_spec orig 16#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i8, hi8, -⟩ := ok_of_spec (Slice.index_usize_spec orig 17#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i9, hi9, -⟩ := ok_of_spec (Slice.index_usize_spec orig 18#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i10, hi10, -⟩ := ok_of_spec (Slice.index_usize_spec orig 19#usize (by simp [Slice.length] at hge ⊢; omega))
        simp only [hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, bind_ok]
        let a4 : Std.Array U8 4#usize := Std.Array.make 4#usize [i3, i4, i5, i6]
        let b4 : Std.Array U8 4#usize := Std.Array.make 4#usize [i7, i8, i9, i10]
        exact ⟨some (.V4 a4, .V4 b4), rfl, fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V4 (core.num.U32.from_be_bytes a4) (core.num.U32.from_be_bytes b4),
            by simp [network_of, lift]⟩⟩

/-! ### All-closed rows invariants -/

private def RowsLaw {Rw Bf Rn : Type} (r : fictionet_core.layer.Rows Rw (conn.Conn Bf Rn)) : Prop :=
  rowsOkN r

private def ClosedRows {Rw Bf Rn : Type} (r : fictionet_core.layer.Rows Rw (conn.Conn Bf Rn))
    (n : Usize) (t : Rw) : Prop :=
  r.count t = ok n ∧
  ∀ i row, i.val < n.val → r.row t i = ok (some row) →
    row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = seq.FAR

private theorem find_for_loop_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (t : Rw) (n : Usize) (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n t)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      Tcp.find_for_loop mem t net sp dp n n at' = ok none
  | 0, at', hk => by
    unfold Tcp.find_for_loop
    have hge : ¬ at' < n := fun h => by have : at'.val < n.val := h; omega
    simp only [hge, ↓reduceIte, lt_irrefl]
  | k + 1, at', hk => by
    unfold Tcp.find_for_loop
    by_cases hlt : at' < n
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < n.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 t at'
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        exact find_for_loop_closed hRows t n hcl net sp dp k at1 (by simp at hat1v; omega)
      | some row =>
        dsimp only
        have hst := (hcl.2 at' row hat ho).1
        have hmp : matches_peer row net sp dp = ok .No := by
          unfold matches_peer matches_peer_early; simp [hst]
        rw [hmp, bind_ok]
        dsimp only
        rw [hat1, bind_ok]
        exact find_for_loop_closed hRows t n hcl net sp dp k at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte, lt_irrefl]

private theorem find_for_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for mem s net sp dp = ok none := by
  unfold Tcp.find_for
  rw [hcl.1, bind_ok]
  exact find_for_loop_closed hRows s.rows n hcl net sp dp n.val 0#usize (by simp)

private theorem connection_loop_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (t : Rw) (n : Usize) (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n t)
    (ends : conn.Ends) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      Tcp.connection_loop mem t ends n at' = ok none
  | 0, at', hk => by
    unfold Tcp.connection_loop
    have hge : ¬ at' < n := fun h => by have : at'.val < n.val := h; omega
    simp only [hge, ↓reduceIte]
  | k + 1, at', hk => by
    unfold Tcp.connection_loop
    by_cases hlt : at' < n
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < n.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 t at'
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        exact connection_loop_closed hRows t n hcl ends k at1 (by simp at hat1v; omega)
      | some row =>
        dsimp only
        have hst := (hcl.2 at' row hat ho).1
        have hmr : matches_row row ends = ok .No := by
          unfold matches_row; simp [hst]
        rw [hmr, bind_ok]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hat1]
        exact connection_loop_closed hRows t n hcl ends k at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]

private theorem report_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Tcp.report mem s e = ok s := by
  unfold Tcp.report
  by_cases hproto : e.protocol != 6#u8
  · simp only [hproto, ↓reduceIte]
  · simp only [hproto, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bs, hbs, -⟩ := within_spec e.packet (UScalar.cast .Usize e.start) (UScalar.cast .Usize e.end)
    have hbs' : fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok bs := by
      unfold fictionet_interface_datagrams.ErroredSharedASliceU8.bytes
      simp only [lift, bind_ok, hbs]
    rw [hbs', bind_ok]
    by_cases hshort2 : Slice.len bs < 2#usize
    · simp only [hshort2, ↓reduceIte]
    · simp only [hshort2, ↓reduceIte]
      obtain ⟨quoted, hq, -⟩ := within_spec e.packet (UScalar.cast .Usize e.upper) (UScalar.cast .Usize e.end)
      have hq' : fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok quoted := by
        unfold fictionet_interface_datagrams.ErroredSharedASliceU8.quoted
        simp only [lift, bind_ok, hq]
      rw [hq', bind_ok]
      by_cases hshort : Slice.len quoted < 8#usize
      · simp only [hshort, ↓reduceIte]
      · simp only [hshort, ↓reduceIte]
        have hge8 : 8 ≤ quoted.length := by
          have : ¬ (Slice.len quoted).val < 8 := hshort
          rw [Slice.len_val] at this; omega
        obtain ⟨orig, horig, -⟩ := within_spec e.packet
          (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
          (UScalar.cast .Usize e.upper)
        have horig' : fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok orig := by
          unfold fictionet_interface_datagrams.ErroredSharedASliceU8.original_header
          simp only [lift, bind_ok, horig]
        rw [horig', bind_ok]
        obtain ⟨oq, hoq, hoq_net⟩ := quoted_ends_ok orig
        rw [hoq, bind_ok]
        cases oq with
        | none => rfl
        | some p =>
          obtain ⟨src, dst⟩ := p
          obtain ⟨net, hnet⟩ := hoq_net src dst rfl
          simp only [uncurry]
          rw [hnet, bind_ok]
          dsimp only
          have hv6 : ∃ v6, fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 := by
            unfold fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6
              fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
              fictionet_interface_datagrams.octet
            have hoct : ∀ idx : Usize, ∃ b, (if idx < Slice.len e.packet then Slice.index_usize e.packet idx else ok 0#u8) = ok b := by
              intro idx
              by_cases hlt : idx < Slice.len e.packet
              · simp only [hlt, ↓reduceIte]
                have hlt' : idx.val < e.packet.length := by simpa [Slice.len_val, Slice.length] using hlt
                obtain ⟨b, hb, -⟩ := ok_of_spec (Slice.index_usize_spec e.packet idx hlt')
                exact ⟨b, hb⟩
              · simp only [hlt, ↓reduceIte]; exact ⟨0#u8, rfl⟩
            split
            · simp only [bind_ok]
              obtain ⟨b, hb⟩ := hoct 8#usize
              rw [hb, bind_ok]
              obtain ⟨s, hs, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b 4#i32 (by decide) (by decide))
              rw [hs, bind_ok]; exact ⟨_, rfl⟩
            · simp only [bind_ok]
              obtain ⟨b, hb⟩ := hoct 0#usize
              rw [hb, bind_ok]
              obtain ⟨s, hs, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b 4#i32 (by decide) (by decide))
              rw [hs, bind_ok]; exact ⟨_, rfl⟩
          obtain ⟨v6, hv6⟩ := hv6
          rw [hv6, bind_ok]
          cases net <;>
          (simp only [bind_ok]
           split
           · rfl
           · have hqt : ∃ qt qi, (if v6 then ok (0#u16, 0#u16) else
                 let i2 := Slice.len orig
                 if i2 >= 4#usize then do
                   let i3 ← Slice.index_usize orig 2#usize
                   let i4 ← lift (core.convert.num.FromU16U8.from i3)
                   let i5 ← i4 <<< 8#i32
                   let i6 ← Slice.index_usize orig 3#usize
                   let i7 ← lift (core.convert.num.FromU16U8.from i6)
                   let i8 ← lift (i5 ||| i7)
                   let i9 ← Slice.index_usize orig 0#usize
                   let i10 ← lift (i9 &&& 15#u8)
                   let i11 ← lift (core.convert.num.FromU16U8.from i10)
                   let i12 ← i11 * 4#u16
                   ok (i8, i12)
                 else ok (0#u16, 0#u16)) = ok (qt, qi) := by
               by_cases hv : v6
               · exact ⟨0#u16, 0#u16, by simp [hv]⟩
               · by_cases h4 : Slice.len orig >= 4#usize
                 · have h4' : 4 ≤ orig.length := by simpa [Slice.len_val, Slice.length] using h4
                   obtain ⟨o2, ho2, -⟩ := ok_of_spec (Slice.index_usize_spec orig 2#usize (by show 2 < orig.length; omega))
                   obtain ⟨o3, ho3, -⟩ := ok_of_spec (Slice.index_usize_spec orig 3#usize (by show 3 < orig.length; omega))
                   obtain ⟨o0, ho0, -⟩ := ok_of_spec (Slice.index_usize_spec orig 0#usize (by show 0 < orig.length; omega))
                   obtain ⟨sh, hsh, -⟩ := ok_of_spec
                     (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from o2) 8#i32 (by decide) (by decide))
                   have hle15 : (core.convert.num.FromU16U8.from (o0 &&& 15#u8)).val ≤ 15 := by
                     simp only [core.convert.num.FromU16U8.from, UScalar.val_and]
                     exact Nat.le_trans Nat.and_le_right (by decide)
                   obtain ⟨mul, hmul, -⟩ := ok_of_spec
                     (UScalar.mul_spec (x := core.convert.num.FromU16U8.from (o0 &&& 15#u8)) (y := 4#u16)
                       (by scalar_tac))
                   refine ⟨sh ||| core.convert.num.FromU16U8.from o3, mul, ?_⟩
                   simp only [hv, Bool.false_eq_true, ↓reduceIte, h4, ho2, ho3, ho0, hsh, hmul, lift, bind_ok]
                 · exact ⟨0#u16, 0#u16, by simp [hv, h4]⟩
             obtain ⟨qt, qi, hqt⟩ := hqt
             rw [hqt, bind_ok]
             simp only [uncurry_apply_pair]
             obtain ⟨b0, hb0, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 0#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b1, hb1, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 1#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b2, hb2, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 2#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b3, hb3, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 3#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b4, hb4, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 4#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b5, hb5, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 5#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b6, hb6, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 6#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b7, hb7, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 7#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨s1, hs1, -⟩ := ok_of_spec
               (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from b0) 8#i32 (by decide) (by decide))
             obtain ⟨s2, hs2, -⟩ := ok_of_spec
               (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from b2) 8#i32 (by decide) (by decide))
             obtain ⟨s3, hs3, -⟩ := ok_of_spec
               (U32.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from b4) 24#i32 (by decide) (by decide))
             obtain ⟨s4, hs4, -⟩ := ok_of_spec
               (U32.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from b5) 16#i32 (by decide) (by decide))
             obtain ⟨s5, hs5, -⟩ := ok_of_spec
               (U32.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from b6) 8#i32 (by decide) (by decide))
             simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hs1, hs2, hs3, hs4, hs5, lift, bind_ok]
             have hconn : ∀ e_ends : conn.Ends, Tcp.connection mem s e_ends = ok none := fun e_ends => by
               unfold Tcp.connection
               rw [hcl.1, bind_ok]
               exact connection_loop_closed hRows s.rows n hcl e_ends n.val 0#usize (by simp)
             rw [hconn, bind_ok])

private theorem offer_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (n at' : Usize) (now : U64)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows)
    (hat : at'.val < n.val) :
    ∃ t', Tcp.offer mem s at' now = ok (none, { s with rows := t' }) ∧
      ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n t' := by
  unfold Tcp.offer
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read]
  obtain ⟨o, back, ho, hmut⟩ := hRows.1 s.rows at'
  rw [hmut, bind_ok]
  simp only [uncurry]
  cases o with
  | none =>
    have hb := hRows.2.2.2 s.rows at' back hmut
    rw [hb]
    exact ⟨s.rows, rfl, hcl⟩
  | some row =>
    dsimp only
    obtain ⟨hst, howes, hwake⟩ := hcl.2 at' row hat ho
    simp only [TcpLayerTier1.offerWakeActive, hst, hwake, lt_irrefl, decide_false,
      Bool.and_false, Bool.or_false, ↓reduceIte, bind_ok, uncurry_apply_pair, howes, Bool.false_eq_true]
    obtain ⟨hcnt', hrow'⟩ := hRows.2.1 s.rows at' row back hmut row
    refine ⟨back (some row), rfl, ?_, ?_⟩
    · rw [hcnt', hcl.1]
    · intro j r' hj hr'
      rw [hrow' j] at hr'
      by_cases hji : j = at'
      · subst hji; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr'; subst hr'
        exact ⟨hst, howes, hwake⟩
      · simp only [hji, ↓reduceIte] at hr'
        exact hcl.2 j r' hj hr'

private theorem choose_len_loop1_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (n : Usize) (now : U64) :
    ∀ (k : Nat) (s : Tcp M Bf Rn Rw Ow) (at' seen : Usize),
      n.val - seen.val ≤ k →
      (seen.val < n.val → at'.val < n.val) →
      ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows →
      ∃ t', Tcp.choose_len_loop1 mem s now n at' seen =
          ok (none, { s with rows := t', prepared := .Nothing }) ∧
        ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n t'
  | 0, s, at', seen, hk, _, hcl => by
    unfold Tcp.choose_len_loop1
    have hge : ¬ seen < n := fun h => by have : seen.val < n.val := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨s.rows, rfl, hcl⟩
  | k + 1, s, at', seen, hk, hat, hcl => by
    unfold Tcp.choose_len_loop1
    by_cases hlt : seen < n
    · simp only [hlt, ↓reduceIte]
      have hs_lt : seen.val < n.val := hlt
      have ha_lt : at'.val < n.val := hat hs_lt
      obtain ⟨t1, hoff, hcl1⟩ := offer_closed hRows s n at' now hcl ha_lt
      rw [hoff, bind_ok]
      simp only [uncurry]
      obtain ⟨seen1, hseen1, hseen1v⟩ := ok_of_spec (UScalar.add_spec (x := seen) (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      rw [hseen1, bind_ok, hat1, bind_ok]
      by_cases heq : at1 = n
      · simp only [heq, ↓reduceIte]
        obtain ⟨t2, hloop, hcl2⟩ := choose_len_loop1_closed hRows n now k { s with rows := t1 }
          0#usize seen1 (by simp at hseen1v; omega) (fun _ => by simp; omega) hcl1
        exact ⟨t2, hloop, hcl2⟩
      · simp only [heq, ↓reduceIte]
        have hat1_lt : at1.val < n.val := by
          have : at1.val ≠ n.val := fun e => heq (UScalar.eq_of_val_eq e)
          simp at hat1v; omega
        obtain ⟨t2, hloop, hcl2⟩ := choose_len_loop1_closed hRows n now k { s with rows := t1 }
          at1 seen1 (by simp at hseen1v; omega) (fun _ => hat1_lt) hcl1
        exact ⟨t2, hloop, hcl2⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨s.rows, rfl, hcl⟩

private theorem earliest_near_max_loop_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (t : Rw) (n : Usize) (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n t) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      Tcp.earliest_near_max_loop mem t n at' = ok seq.FAR
  | 0, at', hk => by
    unfold Tcp.earliest_near_max_loop
    have hge : ¬ at' < n := fun h => by have : at'.val < n.val := h; omega
    simp only [hge, ↓reduceIte]
  | k + 1, at', hk => by
    unfold Tcp.earliest_near_max_loop
    by_cases hlt : at' < n
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < n.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 t at'
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        exact earliest_near_max_loop_closed hRows t n hcl k at1 (by simp at hat1v; omega)
      | some row =>
        dsimp only
        obtain ⟨hst, -, -⟩ := hcl.2 at' row hat ho
        cases hfin : row.incarnation.send.fin <;> cases hidle : row.incarnation.idle <;>
          simpa [hst, hfin, hidle, alive.Conn.idle_on, hat1] using
            earliest_near_max_loop_closed hRows t n hcl k at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]

private theorem earliest_loop_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      TcpLayerHostWalks.walk mem s n seq.FAR at' =
          ok seq.FAR
  | 0, at', hk => by
    unfold Tcp.earliest_loop
    have hge : ¬ at' < n := fun h => by have : at'.val < n.val := h; omega
    simp only [hge, ↓reduceIte]
    obtain ⟨half, hhalf, -⟩ := UScalar.div_spec seq.FAR (y := 2#u64) (by decide)
    rw [hhalf, bind_ok]
    split
    · unfold Tcp.earliest_near_max
      rw [hcl.1, bind_ok]
      exact earliest_near_max_loop_closed hRows s.rows n hcl n.val 0#usize (by simp)
    · rfl
  | k + 1, at', hk => by
    unfold Tcp.earliest_loop
    by_cases hlt : at' < n
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < n.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 s.rows at'
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        exact earliest_loop_closed hRows s n hcl k at1 (by simp at hat1v; omega)
      | some row =>
        dsimp only
        obtain ⟨-, howes, hwake⟩ := hcl.2 at' row hat ho
        simp only [howes, Bool.false_eq_true, ↓reduceIte, hwake, lt_irrefl, bind_ok, hat1]
        exact earliest_loop_closed hRows s n hcl k at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]
      obtain ⟨half, hhalf, -⟩ := UScalar.div_spec seq.FAR (y := 2#u64) (by decide)
      rw [hhalf, bind_ok]
      split
      · unfold Tcp.earliest_near_max
        rw [hcl.1, bind_ok]
        exact earliest_near_max_loop_closed hRows s.rows n hcl n.val 0#usize (by simp)
      · rfl

private theorem choose_rows_cold_loop_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (n : Usize) (now : U64) :
    ∀ (k : Nat) (s : Tcp M Bf Rn Rw Ow) (at' seen : Usize),
      n.val - seen.val ≤ k →
      (seen.val < n.val → at'.val < n.val) →
      ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows →
      ∃ t', Tcp.choose_rows_cold_loop mem s now n at' seen =
          ok (none, { s with rows := t' }) ∧
        ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n t'
  | 0, s, at', seen, hk, _, hcl => by
    unfold Tcp.choose_rows_cold_loop
    have hge : ¬ seen < n := fun h => by have : seen.val < n.val := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨s.rows, rfl, hcl⟩
  | k + 1, s, at', seen, hk, hat, hcl => by
    unfold Tcp.choose_rows_cold_loop
    by_cases hlt : seen < n
    · simp only [hlt, ↓reduceIte]
      have hs_lt : seen.val < n.val := hlt
      have ha_lt : at'.val < n.val := hat hs_lt
      obtain ⟨t1, hoff, hcl1⟩ := offer_closed hRows s n at' now hcl ha_lt
      rw [hoff, bind_ok]
      simp only [uncurry]
      obtain ⟨seen1, hseen1, hseen1v⟩ := ok_of_spec (UScalar.add_spec (x := seen) (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      rw [hseen1, bind_ok, hat1, bind_ok]
      by_cases heq : at1 = n
      · simp only [heq, ↓reduceIte]
        obtain ⟨t2, hloop, hcl2⟩ := choose_rows_cold_loop_closed hRows n now k { s with rows := t1 }
          0#usize seen1 (by simp at hseen1v; omega) (fun _ => by simp; omega) hcl1
        exact ⟨t2, hloop, hcl2⟩
      · simp only [heq, ↓reduceIte]
        have hat1_lt : at1.val < n.val := by
          have : at1.val ≠ n.val := fun e => heq (UScalar.eq_of_val_eq e)
          simp at hat1v; omega
        obtain ⟨t2, hloop, hcl2⟩ := choose_rows_cold_loop_closed hRows n now k { s with rows := t1 }
          at1 seen1 (by simp at hseen1v; omega) (fun _ => hat1_lt) hcl1
        exact ⟨t2, hloop, hcl2⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨s.rows, rfl, hcl⟩

private theorem choose_rows_cold_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize) (now : U64)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows) :
    ∃ t', Tcp.choose_rows_cold mem s now = ok (none, { s with rows := t' }) ∧
      ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n t' := by
  unfold Tcp.choose_rows_cold
  rw [hcl.1, bind_ok]
  let at0 : Usize := if s.turn < n then s.turn else 0#usize
  have hat0 : 0 < n.val → at0.val < n.val := by
    intro hpos; simp only [at0]; split
    · rename_i hlt; exact hlt
    · simp; exact hpos
  have hcond : (if s.turn < n then ok s.turn else ok 0#usize) = ok at0 := by
    simp only [at0]; split <;> rfl
  rw [hcond, bind_ok]
  exact choose_rows_cold_loop_closed hRows n now n.val s at0 0#usize
    (by simp) (by simpa using hat0) hcl

private def owedLen (o : Owed) : Usize :=
  if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN

private theorem fixed_len_add_12 :
    fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (UScalar.add_spec (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize)
    (by rw [usize_max_eq]; have := usize_max_ge_40; simp [fictionet_proto_tcp.segment.FIXED_LEN]; omega))
  have hx32 : x = 32#usize := UScalar.eq_of_val_eq (by simp [fictionet_proto_tcp.segment.FIXED_LEN] at hxv ⊢; exact hxv)
  rw [hx, hx32]

private theorem choose_len_closed_owed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize) (now : U64) (o : Owed)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows)
    (hpos : s.owed_len > 0#usize)
    (ho : Slice.index_usize (lw.view s.owed) s.owed_start = ok o)
    (hdm : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED) :
    let sClk := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
    ∃ t' dm' da',
      Tcp.choose_len mem s now =
        ok (some (owedLen o),
          { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) ∧
      ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n t' ∧
      (dm' = 0#u8 ∨ dm' = DEFERRED_OWED) := by
  have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by unfold DEFERRED_OWED; decide
  have hmor : (DEFERRED_OWED &&& DEFERRED_ROWS) = 0#u8 := by
    unfold DEFERRED_OWED DEFERRED_ROWS; decide
  have hmoo : (DEFERRED_OWED &&& DEFERRED_OWED) = DEFERRED_OWED := by
    unfold DEFERRED_OWED; decide
  have hne0 : (DEFERRED_OWED != 0#u8) = true := by unfold DEFERRED_OWED; decide
  by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
  · simp only [hgt, ↓reduceIte]
    unfold Tcp.choose_len
    simp only [TcpLayerStepClock.clock_at_eq, bind_ok, TcpLayerStepClock.step_clock_ite,
      TcpLayerStepClock.clockAt_clockAt]
    rcases hdm with hdm | hdm
    · refine ⟨s.rows, 0#u8, s.deferred_at, ?_, hcl, Or.inl rfl⟩
      simp only [hpos, hdm, hgt, hm0, lift, bind_ok, uncurry_apply_pair,
        decide_true, Bool.true_or, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, lw.as_ref, ho]
      cases hts : o.ts_present <;> simp [owedLen, hts, fixed_len_add_12, bind_ok]
    · simp only [hpos, hdm, hgt, hne0, decide_true, Bool.true_or, ↓reduceIte, bind_ok,
        uncurry_apply_pair]
      unfold Tcp.maybe_clear_deferred
      by_cases hneq : s.deferred_at != TcpLayerStepClock.clockAt now
      · simp only [hneq, ↓reduceIte]
        unfold Tcp.clear_deferred
        simp only [hdm, hmor, hm0, lift, bind_ok, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hpos, lw.as_ref, ho]
        refine ⟨s.rows, 0#u8, seq.FAR, ?_, hcl, Or.inl rfl⟩
        cases hts : o.ts_present <;> simp [owedLen, hts, fixed_len_add_12, bind_ok]
      · simp only [hneq, Bool.false_eq_true, ↓reduceIte, hpos, hdm, hmoo,
          hne0, lift, bind_ok]
        obtain ⟨t', hcold, hcl'⟩ := choose_rows_cold_closed hRows
          { s with deferred_mask := DEFERRED_OWED, clock := TcpLayerStepClock.clockAt now } n
          (TcpLayerStepClock.clockAt now) hcl
        rw [hcold, bind_ok]
        simp only [uncurry_apply_pair, lw.as_ref, bind_ok, ho]
        refine ⟨t', DEFERRED_OWED, s.deferred_at, ?_, hcl', Or.inr rfl⟩
        cases hts : o.ts_present <;> simp [owedLen, hts, fixed_len_add_12, ho, bind_ok]
  · simp only [hgt, ↓reduceIte]
    unfold Tcp.choose_len
    simp only [TcpLayerStepClock.clock_at_eq, bind_ok, TcpLayerStepClock.step_clock_ite,
      TcpLayerStepClock.clockAt_clockAt]
    rcases hdm with hdm | hdm
    · refine ⟨s.rows, 0#u8, s.deferred_at, ?_, hcl, Or.inl rfl⟩
      simp only [hpos, hdm, hgt, hm0, lift, bind_ok, uncurry_apply_pair,
        decide_true, Bool.true_or, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, lw.as_ref, ho]
      cases hts : o.ts_present <;> simp [owedLen, hts, fixed_len_add_12, bind_ok]
    · simp only [hpos, hdm, hgt, hne0, decide_true, Bool.true_or, ↓reduceIte, bind_ok,
        uncurry_apply_pair]
      unfold Tcp.maybe_clear_deferred
      by_cases hneq : s.deferred_at != s.clock
      · simp only [hneq, ↓reduceIte]
        unfold Tcp.clear_deferred
        simp only [hdm, hmor, hm0, lift, bind_ok, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hpos, lw.as_ref, ho]
        refine ⟨s.rows, 0#u8, seq.FAR, ?_, hcl, Or.inl rfl⟩
        cases hts : o.ts_present <;> simp [owedLen, hts, fixed_len_add_12, bind_ok]
      · simp only [hneq, Bool.false_eq_true, ↓reduceIte, hpos, hdm, hmoo,
          hne0, lift, bind_ok]
        obtain ⟨t', hcold, hcl'⟩ := choose_rows_cold_closed hRows
          { s with deferred_mask := DEFERRED_OWED } n s.clock hcl
        have hsdm : { s with deferred_mask := DEFERRED_OWED } = s := by rw [← hdm]
        rw [hsdm] at hcold
        rw [hcold, bind_ok]
        simp only [uncurry_apply_pair, lw.as_ref, bind_ok, ho]
        refine ⟨t', DEFERRED_OWED, s.deferred_at, ?_, hcl', Or.inr rfl⟩
        cases hts : o.ts_present <;> simp [owedLen, hts, fixed_len_add_12, ho, bind_ok, hdm]

private theorem earliest_deferred_loop_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (fm1 : U64) (s : Tcp M Bf Rn Rw Ow) (floor : U64) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows)
    (hpos : s.owed_len > 0#usize) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      TcpLayerHostWalks.dwalk mem s fm1 false floor n seq.FAR at' = ok fm1
  | 0, at', hk => by
    unfold Tcp.earliest_deferred_loop
    have hge : ¬ at' < n := fun h => by have : at'.val < n.val := h; omega
    simp only [hge, ↓reduceIte, hpos, decide_true, Bool.true_and]
  | k + 1, at', hk => by
    unfold Tcp.earliest_deferred_loop
    by_cases hlt : at' < n
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < n.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 s.rows at'
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        exact earliest_deferred_loop_closed hRows fm1 s floor n hcl hpos k at1
          (by simp at hat1v; omega)
      | some row =>
        dsimp only
        obtain ⟨-, howes, hwake⟩ := hcl.2 at' row hat ho
        simp only [Bool.false_eq_true, ↓reduceIte, howes, hwake, lt_irrefl, bind_ok, hat1]
        exact earliest_deferred_loop_closed hRows fm1 s floor n hcl hpos k at1
          (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte, hpos, decide_true, Bool.true_and]

private theorem earliest_deferred_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows)
    (hpos : s.owed_len > 0#usize)
    (hdm : s.deferred_mask = DEFERRED_OWED) :
    ∃ w, Tcp.earliest_deferred mem s = ok w := by
  unfold Tcp.earliest_deferred
  have hmor : (DEFERRED_OWED &&& DEFERRED_ROWS) = 0#u8 := by
    unfold DEFERRED_OWED DEFERRED_ROWS; decide
  have hsub : 1 ≤ seq.FAR.val := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
  obtain ⟨fm1, hfm1, hfm1v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64) hsub)
  have hfl : ∃ fl, (if s.deferred_at < fm1 then s.deferred_at + 1#u64 else ok fm1) = ok fl := by
    by_cases hlt : s.deferred_at < fm1
    · simp only [hlt, ↓reduceIte]
      have hle : s.deferred_at.val + 1 ≤ UScalar.max .U64 := by
        have h1 : s.deferred_at.val < fm1.val := hlt
        have h2 := fm1.hBounds
        scalar_tac
      obtain ⟨fl, hfl, -⟩ := ok_of_spec (UScalar.add_spec (x := s.deferred_at) (y := 1#u64) hle)
      exact ⟨fl, hfl⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨fm1, rfl⟩
  obtain ⟨fl, hfl⟩ := hfl
  by_cases hclk : s.clock = s.deferred_at
  · refine ⟨fm1, ?_⟩
    have hbne : (s.clock != s.deferred_at) = false := by simp [hclk]
    simp only [hdm, hmor, lift, bind_ok, hfm1, hfl, hcl.1, bne_self_eq_false, hbne, Bool.false_eq_true, ↓reduceIte]
    have heq := earliest_deferred_loop_closed hRows fm1 s fl n hcl hpos n.val 0#usize (by simp)
    simpa [hdm, TcpLayerHostWalks.dwalk] using heq
  · refine ⟨0#u64, ?_⟩
    have hbne : (s.clock != s.deferred_at) = true := by simp [hclk]
    simp only [hdm, hmor, lift, bind_ok, hfm1, hfl, hcl.1, bne_self_eq_false, hbne, ↓reduceIte]

/-! ### Reset encoding and ring-buffer FIFO simulation -/

private def owedBaseSeg (o : Owed) : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := UInt16.ofNat o.ends.local_port.val
        dstPort := UInt16.ofNat o.ends.remote_port.val
        seq := UInt32.ofNat o.seq.val
        ack := UInt32.ofNat o.ack.val
        dataOffset := 0
        reserved := 0
        flags := TcpProtoSpec.Flags.ofNat o.flags.val
        window := 0
        checksum := 0
        urgent := 0 }
    options := if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []
    data := [] }

private def owedSentSeg (o : Owed) : TcpProtoSpec.Segment :=
  TcpProtoSpec.WireRoundTrip.sent (netOf o.ends.network) (owedBaseSeg o)

private def owedBytes (o : Owed) : TcpProtoSpec.Bytes :=
  TcpProtoSpec.WireRoundTrip.encode (netOf o.ends.network) (owedBaseSeg o)

private theorem owedBytes_len (o : Owed) : (owedBytes o).length = (owedLen o).val := by
  cases hts : o.ts_present <;>
    simp [owedBytes, owedBaseSeg, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN,
      TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.headerBytes,
      TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
      TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4]

private theorem owed_write_spec (o : Owed) (out : Slice U8) (hout : out.length = (owedLen o).val) :
    ∃ out' : Slice U8,
      fictionet_proto_tcp.segment.write o.ends.network
        { source_port := o.ends.local_port
          destination_port := o.ends.remote_port
          sequence := o.seq
          acknowledgment := o.ack
          flags := o.flags
          window := 0#u16
          urgent := 0#u16
          options :=
            { mss := none, window_scale := none,
              timestamps := if o.ts_present then some { value := o.ts_val, echo := o.ts_ecr } else none,
              sack_permitted := .No,
              sack := Std.Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
              sack_len := 0#u8 } }
        (Std.Array.empty U8).to_slice (owedLen o) out =
          ok (true, out') ∧
      out'.length = (owedLen o).val ∧
      (octsN out'.val) = owedBytes o ∧
      TcpProtoSpec.Encodes (netOf o.ends.network) (owedSentSeg o) (owedBytes o) := by
  let outgoing : fictionet_proto_tcp.segment.Outgoing :=
    { source_port := o.ends.local_port
      destination_port := o.ends.remote_port
      sequence := o.seq
      acknowledgment := o.ack
      flags := o.flags
      window := 0#u16
      urgent := 0#u16
      options :=
        { mss := none, window_scale := none,
          timestamps := if o.ts_present then some { value := o.ts_val, echo := o.ts_ecr } else none,
          sack_permitted := .No,
          sack := Std.Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
          sack_len := 0#u8 } }
  have hemp : (octsN ((Std.Array.empty U8).to_slice).val) = TcpProtoSpec.WireRoundTrip.optionBytes [] := by
    simp [Std.Array.empty, TcpProtoSpec.WireRoundTrip.optionBytes]
  obtain ⟨⟨b, out'⟩, hw, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
    (Std.Array.empty U8).to_slice (owedLen o) out [] hemp
    (fun _ hx => by simp at hx)
  have hnet_eq : (match o.ends.network with
      | .V4 s d => TcpProtoSpec.Network.ipv4 s.bv d.bv
      | .V6 s d => TcpProtoSpec.Network.ipv6 s.bv d.bv) = netOf o.ends.network := by
    cases o.ends.network <;> rfl
  have hdrop : out.val.drop (owedLen o).val = [] := by
    rw [List.drop_eq_nil_iff]; exact Nat.le_of_eq hout
  rw [hdrop] at hm
  cases hts : o.ts_present <;> cases b with
  | false =>
    exfalso
    simp only [outgoing, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN,
      List.nil_append, List.append_nil, List.map_nil, List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hm hout ⊢
    apply hm.2
    refine ⟨by omega, by decide, ?_, ?_, ?_⟩
    · exact ⟨fun x hx => by simp at hx; try (subst hx; trivial),
        by simp [TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
          TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4]⟩
    · simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
        TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
        TcpProtoSpec.WireRoundTrip.be4]
    · cases o.ends.network <;>
        simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4, TcpProtoSpec.maxSegmentLen]
  | true =>
    simp only [outgoing, owedLen, hts, List.nil_append, List.append_nil, List.map_nil, Nat.lt_irrefl,
      ↓reduceIte, hnet_eq] at hm
    obtain ⟨-, henc_eq, henc⟩ := hm
    have henc_eq' : (octsN out'.val) = owedBytes o := by
      cases hnet : o.ends.network <;> simp only [hnet] at henc_eq <;>
        simpa [owedBytes, owedBaseSeg, hts, netOf, hnet] using henc_eq
    have henc' : TcpProtoSpec.Encodes (netOf o.ends.network) (owedSentSeg o) (owedBytes o) := by
      rw [← henc_eq']
      cases hnet : o.ends.network <;> simp only [hnet] at henc <;>
        simpa [owedSentSeg, owedBaseSeg, hts, netOf, hnet] using henc
    have hlen' : out'.length = (owedLen o).val := by
      have h1 : (octsN out'.val).length = out'.length := by simp [Slice.length]
      rw [← h1, henc_eq']
      exact owedBytes_len o
    exact ⟨out', by simpa [outgoing, owedLen, hts] using hw, by simpa [owedLen, hts] using hlen', henc_eq', henc'⟩

private theorem owed_encodes (o : Owed) :
    TcpProtoSpec.Encodes (netOf o.ends.network) (owedSentSeg o) (owedBytes o) := by
  have hle40 : (owedLen o).val ≤ 40 := by
    cases hts : o.ts_present <;> simp [owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN]
  let buf : Slice U8 := Slice.from (List.replicate (owedLen o).val 0#u8)
    (by rw [List.length_replicate]; have := usize_max_ge_40; omega)
  have hlen : buf.length = (owedLen o).val := by simp [buf, Slice.length]
  obtain ⟨_, _, _, _, h⟩ := owed_write_spec o buf hlen
  exact h

private theorem owed_rstFormOk (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment) (rep : arrive.Reply)
    (o : Owed)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hports : UInt16.ofNat o.ends.local_port.val = s_in.header.dstPort ∧
      UInt16.ofNat o.ends.remote_port.val = s_in.header.srcPort)
    (howed : match rep with
      | .None => False
      | .Reset q => o.seq = q ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
      | .ResetAck a => o.seq = 0#u32 ∧ o.ack = a ∧ o.flags = (arrive.RST ||| arrive.ACK)) :
    TcpProtoSpec.RstFormOk s_in (owedSentSeg o) := by
  obtain ⟨rep', hrep', _, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg s_in hseq hf ht hlt
  rw [hrep] at hrep'
  obtain rfl := ok_inj hrep'
  have hsame := TcpProtoSpec.WireRoundTrip.sent_same (netOf o.ends.network) (owedBaseSeg o)
  obtain ⟨-, -, hsp, hdp, hsq, hak, hfl, -, -, -⟩ := hsame
  change (owedSentSeg o).header.srcPort = UInt16.ofNat o.ends.local_port.val at hsp
  change (owedSentSeg o).header.dstPort = UInt16.ofNat o.ends.remote_port.val at hdp
  change (owedSentSeg o).header.seq = UInt32.ofNat o.seq.val at hsq
  change (owedSentSeg o).header.ack = UInt32.ofNat o.ack.val at hak
  change (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat o.flags.val at hfl
  unfold TcpProtoSpec.RstFormOk
  cases ha : s_in.header.flags.ack with
  | true =>
    have e := hrf_ack hrst ha; subst e
    obtain ⟨h1, -, h3⟩ := howed
    have hfl' : (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat 4 := by
      rw [hfl, h3]; simp [arrive.RST]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1, hack]⟩
  | false =>
    obtain ⟨a, e, ha_eq⟩ := hrf_noack hrst ha; subst e
    obtain ⟨h1, h2, h3⟩ := howed
    have hfl' : (owedSentSeg o).header.flags = TcpProtoSpec.Flags.ofNat 20 := by
      rw [hfl, h3]; simp [arrive.RST, arrive.ACK, UScalar.val_or]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1]; rfl, by rw [hak, h2, ha_eq]⟩

private structure QueueMatch {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (cap : Nat) (s : Tcp M Bf Rn Rw Ow) (q : List TcpProtoSpec.HostCalls.QueuedReply) : Prop where
  cap_eq : (lw.view s.owed).length = cap
  cap_pos : 0 < cap
  cap_add : cap + cap ≤ Usize.max
  start_lt : s.owed_start.val < cap
  len_le : s.owed_len.val ≤ cap
  q_len : q.length = s.owed_len.val
  entry : ∀ (k : Nat) (hk : k < q.length),
    let idx := (s.owed_start.val + k) % cap
    let o := (lw.view s.owed).val[idx]'(by show idx < (lw.view s.owed).length; rw [cap_eq]; exact Nat.mod_lt _ cap_pos)
    ∃ a r bs, q[k] = .reply a r bs ∧
      r = owedSentSeg o ∧
      bs = owedBytes o ∧
      a.destination = localAddrOf o.ends.network ∧
      a.source = remoteAddrOf o.ends.network

private theorem mod_add_ne {cap st k len : Nat} (hst : st < cap)
    (hk : k < len) (hlen : len < cap) :
    (st + k) % cap ≠ (st + len) % cap := by
  intro heq
  have h1 : (st + k) % cap = if st + k < cap then st + k else st + k - cap := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (st + len) % cap = if st + len < cap then st + len else st + len - cap := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at heq
  split at heq <;> split at heq <;> omega

private theorem owe_none_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s q) (hlt : s.owed_len.val < cap) (ends : conn.Ends)
    (ts_present : Bool) (ts_val ts_ecr : U32) :
    ∃ s', Tcp.owe_with_ts mem s ends .None 0#u8 none ts_present ts_val ts_ecr = ok s' ∧
      QueueMatch lw cap s' q ∧ s'.rows = s.rows ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = s.deferred_mask := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, hback⟩ := lw.as_mut s.owed
  rw [hmut, bind_ok]
  simp only [uncurry]
  have hnot : ¬ (s.owed_len >= Slice.len (lw.view s.owed)) := by
    intro hge; have : (Slice.len (lw.view s.owed)).val ≤ s.owed_len.val := hge
    rw [Slice.len_val, hq.cap_eq] at this; omega
  simp only [hnot, ↓reduceIte]
  refine ⟨{ s with owed := back (lw.view s.owed) }, rfl, ?_, rfl, rfl, rfl⟩
  have hv : lw.view (back (lw.view s.owed)) = lw.view s.owed := hback _ rfl
  exact
    { cap_eq := by rw [hv]; exact hq.cap_eq
      cap_pos := hq.cap_pos
      cap_add := hq.cap_add
      start_lt := hq.start_lt
      len_le := hq.len_le
      q_len := hq.q_len
      entry := fun k hk => by simp only [hv]; exact hq.entry k hk }

private theorem owe_push_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s q) (hlt : s.owed_len.val < cap) (ends : conn.Ends)
    (rep : arrive.Reply) (hne : rep ≠ .None)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (arr : TcpProtoSpec.HostForm.Arriving)
    (hdest : arr.destination = localAddrOf ends.network)
    (hsrc : arr.source = remoteAddrOf ends.network) :
    ∃ (s' : Tcp M Bf Rn Rw Ow) (o : Owed),
      Tcp.owe_with_ts mem s ends rep 0#u8 none ts_present ts_val ts_ecr = ok s' ∧
      o.ends = ends ∧
      (match rep with
        | .None => False
        | .Reset sq => o.seq = sq ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
        | .ResetAck ak => o.seq = 0#u32 ∧ o.ack = ak ∧ o.flags = (arrive.RST ||| arrive.ACK)) ∧
      QueueMatch lw cap s' (q ++ [.reply arr (owedSentSeg o) (owedBytes o)]) ∧
      s'.rows = s.rows ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = s.deferred_mask := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, hback⟩ := lw.as_mut s.owed
  rw [hmut, bind_ok]
  simp only [uncurry]
  have hnot : ¬ (s.owed_len >= Slice.len (lw.view s.owed)) := by
    intro hge; have : (Slice.len (lw.view s.owed)).val ≤ s.owed_len.val := hge
    rw [Slice.len_val, hq.cap_eq] at this; omega
  simp only [hnot, ↓reduceIte]
  have hsum_le : s.owed_start.val + s.owed_len.val ≤ UScalar.max .Usize := by
    rw [usize_max_eq]; have := hq.start_lt; have := hq.cap_add; omega
  obtain ⟨at0, hat0, hat0v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) hsum_le)
  have hmod : ∃ at1, (if at0 >= Slice.len (lw.view s.owed) then at0 - Slice.len (lw.view s.owed) else ok at0) = ok at1 ∧
      at1.val = (s.owed_start.val + s.owed_len.val) % cap ∧ at1.val < (lw.view s.owed).length := by
    by_cases hge : at0 >= Slice.len (lw.view s.owed)
    · simp only [hge, ↓reduceIte]
      have hge' : cap ≤ at0.val := by
        have : (Slice.len (lw.view s.owed)).val ≤ at0.val := hge
        rwa [Slice.len_val, hq.cap_eq] at this
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.sub_spec (x := at0)
        (y := Slice.len (lw.view s.owed)) (by rw [Slice.len_val, hq.cap_eq]; exact hge'))
      refine ⟨at1, hat1, ?_, ?_⟩
      · rw [hat1v.1, Slice.len_val, hq.cap_eq, hat0v]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hq.start_lt; omega)]
      · rw [hat1v.1, Slice.len_val, hq.cap_eq]; have := hq.start_lt; omega
    · simp only [hge, ↓reduceIte]
      have hlt' : at0.val < cap := by
        have : ¬ (Slice.len (lw.view s.owed)).val ≤ at0.val := hge
        rw [Slice.len_val, hq.cap_eq] at this; omega
      refine ⟨at0, rfl, ?_, by rw [hq.cap_eq]; exact hlt'⟩
      rw [hat0v, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨at1, hat1, hat1m, hat1_lt⟩ := hmod
  obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize)
    (by rw [usize_max_eq]; have := hq.cap_add; simp; omega))
  have finish_push : ∀ (o : Owed),
      o.ends = ends →
      (match rep with
        | .None => False
        | .Reset sq => o.seq = sq ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
        | .ResetAck ak => o.seq = 0#u32 ∧ o.ack = ak ∧ o.flags = (arrive.RST ||| arrive.ACK)) →
      ∀ (places1 : Slice Owed), Slice.update (lw.view s.owed) at1 o = ok places1 →
      QueueMatch lw cap { s with owed := back places1, owed_len := len1 }
        (q ++ [.reply arr (owedSentSeg o) (owedBytes o)]) := by
    intro o ho_ends _ places1 hupd
    obtain ⟨p1', hp1', hp1'v⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    rw [hupd] at hp1'; obtain rfl := ok_inj hp1'
    have hlen_p1 : places1.length = (lw.view s.owed).length := by
      simp [Slice.length, hp1'v]
    have hv : lw.view (back places1) = places1 := hback places1 hlen_p1
    have hvp : (lw.view (back places1)).val = (lw.view s.owed).val.set at1.val o := by
      rw [hv, hp1'v]; simp [Slice.set, Slice.setAtNat]
    refine
      { cap_eq := by rw [hv, hlen_p1, hq.cap_eq]
        cap_pos := hq.cap_pos
        cap_add := hq.cap_add
        start_lt := hq.start_lt
        len_le := by dsimp only; simp at hlen1v; omega
        q_len := by dsimp only; simp [hq.q_len, hlen1v]
        entry := fun k hk => ?_ }
    have hk_le : k ≤ q.length := by simp at hk; omega
    by_cases hkq : k < q.length
    · have hne_idx : (s.owed_start.val + k) % cap ≠ at1.val := by
        rw [hat1m]
        exact mod_add_ne hq.start_lt (by rw [← hq.q_len]; exact hkq) hlt
      have hget_q : (q ++ [.reply arr (owedSentSeg o) (owedBytes o)])[k] = q[k] :=
        List.getElem_append_left hkq
      have hget_v : (lw.view (back places1)).val[(s.owed_start.val + k) % cap]'(by show _ < (lw.view (back places1)).length; rw [hv, hlen_p1, hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) =
          (lw.view s.owed).val[(s.owed_start.val + k) % cap]'(by show _ < (lw.view s.owed).length; rw [hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) := by
        simp only [hvp, List.getElem_set_ne (Ne.symm hne_idx)]
      simp only [hget_q, hget_v]
      exact hq.entry k hkq
    · have hkeq : k = q.length := by omega
      subst hkeq
      have hget_q : (q ++ [.reply arr (owedSentSeg o) (owedBytes o)])[q.length] = .reply arr (owedSentSeg o) (owedBytes o) := by
        simp
      have hidx_eq : (s.owed_start.val + q.length) % cap = at1.val := by
        rw [hq.q_len, hat1m]
      have hget_v : (lw.view (back places1)).val[(s.owed_start.val + q.length) % cap]'(by show _ < (lw.view (back places1)).length; rw [hv, hlen_p1, hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) = o := by
        simp only [hvp, hidx_eq, List.getElem_set_self]
      exact ⟨arr, owedSentSeg o, owedBytes o, hget_q, by simp [hget_v], by simp [hget_v],
        by simp [hget_v, ho_ends, hdest], by simp [hget_v, ho_ends, hsrc]⟩
  cases rep with
  | None => exact absurd rfl hne
  | Reset sq =>
    dsimp only
    let o : Owed :=
      { ends := ends, seq := sq, ack := 0#u32, flags := arrive.RST, tos := 0#u8, hop_limit := none,
        ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }
    obtain ⟨places1, hupd, -⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    rw [hat0, bind_ok, hat1, bind_ok, hupd, bind_ok, hlen1, bind_ok]
    exact ⟨_, o, rfl, rfl, ⟨rfl, rfl, rfl⟩, finish_push o rfl ⟨rfl, rfl, rfl⟩ places1 hupd, rfl, rfl, rfl⟩
  | ResetAck ak =>
    dsimp only
    let o : Owed :=
      { ends := ends, seq := 0#u32, ack := ak, flags := arrive.RST ||| arrive.ACK, tos := 0#u8, hop_limit := none,
        ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }
    obtain ⟨places1, hupd, -⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    simp only [lift, bind_ok]
    rw [hat0, bind_ok, hat1, bind_ok, hupd, bind_ok, hlen1, bind_ok]
    exact ⟨_, o, rfl, rfl, ⟨rfl, rfl, rfl⟩, finish_push o rfl ⟨rfl, rfl, rfl⟩ places1 hupd, rfl, rfl, rfl⟩

private theorem take_owed_pop_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {a : TcpProtoSpec.HostForm.Arriving}
    {r : TcpProtoSpec.Segment} {bs : TcpProtoSpec.Bytes}
    {rest : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s (.reply a r bs :: rest)) :
    ∃ (o : Owed) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_owed mem s = ok (o, s') ∧
      r = owedSentSeg o ∧ bs = owedBytes o ∧
      a.destination = localAddrOf o.ends.network ∧ a.source = remoteAddrOf o.ends.network ∧
      QueueMatch lw cap s' rest ∧
      s'.rows = s.rows ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = (s.deferred_mask &&& ~~~DEFERRED_OWED) := by
  unfold Tcp.take_owed
  rw [lw.as_ref, bind_ok]
  have hst_lt : s.owed_start.val < (lw.view s.owed).length := by rw [hq.cap_eq]; exact hq.start_lt
  obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hst_lt)
  rw [ho, bind_ok]
  dsimp only
  have h1 : s.owed_start.val + 1 ≤ Usize.max := by
    have := hq.start_lt; have := hq.cap_add; omega
  obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := 1#usize) (by rw [usize_max_eq]; simp; omega))
  have hafter : ∃ a1, after s.owed_start (Slice.len (lw.view s.owed)) = ok a1 ∧
      a1.val = (s.owed_start.val + 1) % cap ∧ a1.val < cap := by
    unfold after
    rw [hnext, bind_ok]
    by_cases hlt : next < Slice.len (lw.view s.owed)
    · simp only [hlt, ↓reduceIte]
      have hlt' : next.val < cap := by
        have : next.val < (Slice.len (lw.view s.owed)).val := hlt
        rwa [Slice.len_val, hq.cap_eq] at this
      exact ⟨next, rfl, by rw [Nat.mod_eq_of_lt (by simp at hnextv; omega)]; simp at hnextv; omega, hlt'⟩
    · simp only [hlt, ↓reduceIte]
      have heq : s.owed_start.val + 1 = cap := by
        have : ¬ next.val < (Slice.len (lw.view s.owed)).val := hlt
        rw [Slice.len_val, hq.cap_eq] at this
        have := hq.start_lt; simp at hnextv; omega
      exact ⟨0#usize, rfl, by simp [heq], hq.cap_pos⟩
  obtain ⟨a1, ha1, ha1m, ha1_lt⟩ := hafter
  have hpos : 0 < s.owed_len.val := by have := hq.q_len; simp at this; omega
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := s.owed_len) (y := 1#usize) (by simp; omega))
  rw [ha1, bind_ok, hd, bind_ok]
  simp only [lift, bind_ok]
  have h0 := hq.entry 0 (by simp)
  have hmod0 : (s.owed_start.val + 0) % cap = s.owed_start.val := by
    simp [Nat.mod_eq_of_lt hq.start_lt]
  simp only [List.getElem_cons_zero, hmod0] at h0
  rw [← hov] at h0
  obtain ⟨a', r', bs', hq0, h01, h02, h03, h04⟩ := h0
  cases hq0
  have hqm : ∀ dat, QueueMatch lw cap
      { s with owed_start := a1, owed_len := d,
               deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED, deferred_at := dat } rest := fun dat =>
    { cap_eq := hq.cap_eq
      cap_pos := hq.cap_pos
      cap_add := hq.cap_add
      start_lt := ha1_lt
      len_le := by dsimp only; have := hq.len_le; simp at hdv; omega
      q_len := by dsimp only; have := hq.q_len; simp at this hdv; omega
      entry := fun k hk => by
        have hk1 : k + 1 < (.reply a r bs :: rest).length := by simp; omega
        have hmodk : (a1.val + k) % cap = (s.owed_start.val + (k + 1)) % cap := by
          rw [ha1m, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
        have he := hq.entry (k + 1) hk1
        simp only [List.getElem_cons_succ, ← hmodk] at he
        exact he }
  split
  · exact ⟨o, _, rfl, h01, h02, h03, h04, hqm seq.FAR, rfl, rfl, rfl⟩
  · exact ⟨o, _, rfl, h01, h02, h03, h04, hqm s.deferred_at, rfl, rfl, rfl⟩

private theorem send_of_owed_facts (o : Owed) :
    ∃ rq, send_of_owed o (owedLen o) = ok rq ∧
      (toAddrN rq.source) = localAddrOf o.ends.network ∧
      (toAddrN rq.destination) = remoteAddrOf o.ends.network ∧
      rq.protocol = 6#u8 ∧
      rq.payload.val = (owedLen o).val := by
  let p32 : U32 := if o.ts_present then 32#u32 else 20#u32
  have hp32_val : p32.val = (owedLen o).val := by
    cases hts : o.ts_present <;> simp [p32, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN]
  have hlen : fictionet_interface_datagrams.length (owedLen o) = ok p32 := by
    unfold fictionet_interface_datagrams.length
    have h32 : (core.num.U32.MAX : U32).val = 4294967295 := by decide
    have hle40 : (owedLen o).val ≤ 40 := by
      cases hts : o.ts_present <;> simp [owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN]
    have hle : ¬ (owedLen o) > UScalar.cast .Usize core.num.U32.MAX := by
      intro hgt
      have h1 : (UScalar.cast .Usize core.num.U32.MAX).val < (owedLen o).val := hgt
      have h2 : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
        rw [UScalar.cast_val_eq, h32]
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega
    simp only [lift, bind_ok, hle, ↓reduceIte, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hp32_val]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  cases hnet : o.ends.network with
  | V4 l r =>
    refine ⟨{ source := .V4 (core.num.U32.to_be_bytes l)
              destination := .V4 (core.num.U32.to_be_bytes r)
              protocol := PROTOCOL
              tos := o.tos
              hop_limit := o.hop_limit
              dont_fragment := true
              options := ()
              payload := p32
              receiver_limit := none
              initializing := false }, ?_, ?_, ?_, by simp [PROTOCOL], hp32_val⟩
    · unfold send_of_owed send_of_with
      simp only [hnet, TcpLayerHost.addresses_of_v4, hlen, bind_ok, uncurry]
    · simp [localAddrOf, AddressOctets.u32_from_to]
    · simp [remoteAddrOf, AddressOctets.u32_from_to]
  | V6 l r =>
    refine ⟨{ source := .V6 (core.num.U128.to_be_bytes l)
              destination := .V6 (core.num.U128.to_be_bytes r)
              protocol := PROTOCOL
              tos := o.tos
              hop_limit := o.hop_limit
              dont_fragment := true
              options := ()
              payload := p32
              receiver_limit := none
              initializing := false }, ?_, ?_, ?_, by simp [PROTOCOL], hp32_val⟩
    · unfold send_of_owed send_of_with
      simp only [hnet, TcpLayerHost.addresses_of_v6, hlen, bind_ok, uncurry]
    · simp [localAddrOf, AddressOctets.u128_from_to]
    · simp [remoteAddrOf, AddressOctets.u128_from_to]

/-! ### `HostForm` / `HostCalls` log invariants and `Kept` steppers -/

private def HostNoConnOk (hl : List (TcpProtoSpec.HostForm.HostEv Msg)) : Prop :=
  ∀ e ∈ hl,
    (match e with
      | .conn .. | .listen .. | .refused .. => False
      | _ => True) ∧
    TcpProtoSpec.HostForm.EvOk (fun _ => []) [] e

private theorem names_nil_of_noConn {hl : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (h : HostNoConnOk hl) : TcpProtoSpec.HostForm.names hl = [] := by
  induction hl with
  | nil => rfl
  | cons e rest ih =>
    have he := (h e List.mem_cons_self).1
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases e with
    | conn _ _ => exact he.elim
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ =>
      exact hrest

private theorem hostNoConnOk_take {hl : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (h : HostNoConnOk hl) (i : Nat) : HostNoConnOk (hl.take i) :=
  fun e he => h e (List.mem_of_mem_take he)

private theorem unmatchedIcmp_of_noConn {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    (closed : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l)) :
    TcpProtoSpec.HostCalls.UnmatchedIcmpOk cfgOf secret tolPpm cfg l := by
  intro i _ _ _ _ pair _ cs _
  have closedPrefix : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l.take i)) := by
    intro event member
    apply closed event
    rw [← List.take_append_drop i l, TcpProtoSpec.HostCalls.toHostLog_append]
    exact List.mem_append_left _ member
  simp [TcpProtoSpec.HostForm.held, names_nil_of_noConn closedPrefix]

private theorem hostThrottle_of_noConn {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    (closed : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l)) :
    TcpProtoSpec.HostCalls.HostChallengeThrottleOk cfgOf secret tolPpm cfg l := by
  apply TcpProtoSpec.HostCalls.hostChallengeThrottleOk_of_none
  intro _ nm event _ _ member _
  exact (closed (.conn nm event) (List.mem_of_getElem? member)).1.elim

private theorem evOk_of_names_nil {pre : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (hn : TcpProtoSpec.HostForm.names pre = []) {e : TcpProtoSpec.HostForm.HostEv Msg}
    (hne : match e with | .conn .. | .listen .. | .refused .. => False | _ => True)
    (hok : TcpProtoSpec.HostForm.EvOk (fun _ => []) [] e) :
    TcpProtoSpec.HostForm.EvOk (fun _ => []) pre e := by
  have hheld : TcpProtoSpec.HostForm.held (fun _ => []) pre = ⟨[], []⟩ := by
    simp [TcpProtoSpec.HostForm.held, hn]
  cases e with
  | conn _ _ | listen _ _ _ _ | refused _ _ _ _ => exact hne.elim
  | closed _ _ _ =>
    simp only [TcpProtoSpec.HostForm.EvOk, hheld]
    simpa [TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostForm.held,
      TcpProtoSpec.HostForm.names] using hok
  | ignored _ _ =>
    simp only [TcpProtoSpec.HostForm.EvOk, hheld]
    simpa [TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostForm.held,
      TcpProtoSpec.HostForm.names] using hok
  | discarded _ _ _ _ _ => exact hok

private theorem pairwise_toHostLog {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l) :
    List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb)
      (TcpProtoSpec.HostCalls.toHostLog l) := by
  induction l with
  | nil => exact .nil
  | cons e rest ih =>
    rw [TcpProtoSpec.HostCalls.NonDecreasing, List.pairwise_cons] at hnd
    have hmem_time : ∀ x ∈ TcpProtoSpec.HostCalls.toHostLog rest,
        HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) →
        ∃ c ∈ rest, c.time = x.time := by
      intro x hx hncr
      clear ih hnd e hnc
      induction rest with
      | nil => cases hx
      | cons y ys ihy =>
        cases y with
        | host he =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.host he, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | closedOwe t a r bs =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.closedOwe t a r bs, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | listenOwe t nm a r bs =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.listenOwe t nm a r bs, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | connRstOwe _ _ _ _ _ _ _ | abortOwe _ _ _ _ _
        | queueReport _ _ _ | negativeAdvice _ _ _ | unsentSeg _ _ _ _ _ =>
          exact (hncr _ List.mem_cons_self).1.elim
        | sendReply _ _ _ _ | unsentReply _ _ _ _ _
        | sendConnReply _ _ _ _ _ | unsentConnReply _ _ _ _ _ _
        | flushAbort _ _ | deferred _ _ | pullReport _ _ _
        | unmatchedIcmp _ _ | unmatchedPath _ _ _ _ _
        | hostRefused _ _ _ | localSetting _ _ | clockTick _ | upperRefusal _ =>
          obtain ⟨c, hc, ht⟩ := ihy hx hncr
          exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
    cases e with
    | host he =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | closedOwe t a r bs =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | listenOwe t nm a r bs =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | connRstOwe _ _ _ _ _ _ _ | abortOwe _ _ _ _ _
    | queueReport _ _ _ | negativeAdvice _ _ _ | unsentSeg _ _ _ _ _ =>
      exact (hnc _ List.mem_cons_self).1.elim
    | sendReply _ _ _ _ | unsentReply _ _ _ _ _
    | sendConnReply _ _ _ _ _ | unsentConnReply _ _ _ _ _ _
    | flushAbort _ _ | deferred _ _ | pullReport _ _ _
    | unmatchedIcmp _ _ | unmatchedPath _ _ _ _ _
    | hostRefused _ _ _ | localSetting _ _ | clockTick _ | upperRefusal _ =>
      exact ih hnc hnd.2

private theorem hostFinished_of_noConn {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l) :
    (TcpProtoSpec.HostForm.form Msg cfgOf secret tolPpm cfg).Finished
      (TcpProtoSpec.HostCalls.toHostLog l) := by
  have hnames := names_nil_of_noConn hnc
  refine ⟨fun _ => [], ⟨(fun nm hm => by rw [hnames] at hm; cases hm), ?_⟩,
    ⟨(fun nm hm => by rw [hnames] at hm; cases hm),
     (fun nm hm => by rw [hnames] at hm; cases hm)⟩⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, pairwise_toHostLog hnc hnd⟩
  · intro i e hi
    have hmem : e ∈ TcpProtoSpec.HostCalls.toHostLog l := List.mem_of_getElem? hi
    obtain ⟨hne, hok⟩ := hnc e hmem
    exact evOk_of_names_nil (names_nil_of_noConn (hostNoConnOk_take hnc i)) hne hok
  · intro i nm x hi
    have hmem : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro i t lw la hi
    have hmem : TcpProtoSpec.HostForm.HostEv.refused t lw la .portInUse ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro i nm₁ nm₂ p _ hp
    simp [TcpProtoSpec.HostForm.recordAt, TcpProtoSpec.HostForm.stateOf,
      TcpProtoSpec.HostForm.current] at hp
  · intro i nm x _ _ _ _ _ hi
    have hmem : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro i nm₁ nm₂ aw₁ _ _ haw
    simp [TcpProtoSpec.HostForm.recordAt, TcpProtoSpec.HostForm.stateOf,
      TcpProtoSpec.HostForm.current] at haw
  · intro nm hm
    rw [hnames] at hm; cases hm

private theorem nonDecreasing_snoc {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {e : TcpProtoSpec.HostCalls.CallsEv Msg}
    {t : Nat}
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l)
    (he : e.time = some t)
    (hle : (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg).latest l ≤ t) :
    TcpProtoSpec.HostCalls.NonDecreasing (l ++ [e]) := by
  unfold TcpProtoSpec.HostCalls.NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
  rw [List.mem_singleton] at hb; subst hb
  rw [he] at htb; cases htb
  exact Nat.le_trans
    (TcpProtoSpec.HostCalls.latest_ge_of_mem (cfgOf := cfgOf) (secret := secret)
      (tolPpm := tolPpm) (cfg := cfg) ha hta) hle

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

private theorem kept_step {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf)}
    {l es : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {h xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr)}
    (k : Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg) rd l h)
    (hall : (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg).Allowed (l ++ es))
    (hb : es.flatMap TcpProtoSpec.HostCalls.CallsEv.below = tookBelow rd h xs)
    (ha : es.flatMap TcpProtoSpec.HostCalls.CallsEv.above = tookAbove rd h xs)
    (hu : List.Forall₂ rd.up (ups xs) (es.flatMap TcpProtoSpec.HostCalls.CallsEv.up))
    (hd : List.Forall₂ rd.down (downs xs) (es.flatMap TcpProtoSpec.HostCalls.CallsEv.down)) :
    Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg) rd (l ++ es) (h ++ xs) where
  allowed := hall
  below := by
    have kb : l.flatMap TcpProtoSpec.HostCalls.CallsEv.below = tookBelow rd [] h := k.below
    show (l ++ es).flatMap TcpProtoSpec.HostCalls.CallsEv.below = tookBelow rd [] (h ++ xs)
    rw [List.flatMap_append, kb, tookBelow_append, List.nil_append, hb]
  above := by
    have ka : l.flatMap TcpProtoSpec.HostCalls.CallsEv.above = tookAbove rd [] h := k.above
    show (l ++ es).flatMap TcpProtoSpec.HostCalls.CallsEv.above = tookAbove rd [] (h ++ xs)
    rw [List.flatMap_append, ka, tookAbove_append, List.nil_append, ha]
  up := by
    show List.Forall₂ rd.up (ups (h ++ xs)) ((l ++ es).flatMap TcpProtoSpec.HostCalls.CallsEv.up)
    rw [ups_append, List.flatMap_append]
    exact forall₂_append k.up hu
  down := by
    show List.Forall₂ rd.down (downs (h ++ xs)) ((l ++ es).flatMap TcpProtoSpec.HostCalls.CallsEv.down)
    rw [downs_append, List.flatMap_append]
    exact forall₂_append k.down hd

/-! ### Stepping `take_with_ce` on all-closed rows -/

private theorem take_falls_to_general {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (now : U64) :
    Tcp.take mem s net bytes syns now =
      Tcp.take_general mem s net bytes syns false now := by
  let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
  let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  have hsc : Tcp.step_clock mem s now = ok (now1, sClk) := by
    rw [TcpLayerStepClock.step_clock_ite]; by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [now1, sClk, hgt]
  have hsClk_rows : sClk.rows = s.rows := by dsimp [sClk]; split <;> rfl
  have hcl1 : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n sClk.rows := hsClk_rows ▸ hcl
  have htg_idem : Tcp.take_general mem sClk net bytes syns false now1 =
      Tcp.take_general mem s net bytes syns false now := by
    rw [TcpLayerStepClock.take_general_step mem s, ← TcpLayerStepClock.stepped_eq]; rfl
  unfold Tcp.take
  rw [hsc, bind_ok]
  simp only [uncurry_apply_pair]
  rw [← htg_idem]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hge : 20 ≤ bytes.length := by
      have : 20 ≤ (Slice.len bytes).val := h20; rwa [Slice.len_val] at this
    have hbe : ∀ (at' : Usize), at'.val + 4 ≤ bytes.length → ∃ w, be32 bytes at' = ok w := by
      intro at' hlt'
      have eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
      rw [eq]
      obtain ⟨w, hw, -⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
      exact ⟨w, hw⟩
    obtain ⟨w0, hw0⟩ := hbe 0#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨i2, hi2, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    obtain ⟨w1, hw1⟩ := hbe 4#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨w2, hw2⟩ := hbe 8#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨w3, hw3⟩ := hbe 12#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    obtain ⟨w4, hw4⟩ := hbe 16#usize (by simp [Slice.length] at hge ⊢; omega)
    have hi4_le : (UScalar.cast .Usize i4).val * 4 ≤ UScalar.max .Usize := by
      rw [usize_max_eq]
      have hw3b : w3.val < 2 ^ 32 := by have := w3.hBounds; simpa using this
      have hi4_lt : i4.val < 16 := by
        rw [hi4v, Nat.shiftRight_eq_div_pow]; simp; omega
      have hcast : (UScalar.cast .Usize i4).val = i4.val := by
        rw [UScalar.cast_val_eq]
        rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; try omega)
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> (simp [Usize.numBits, h]; omega)
    obtain ⟨hlen, hhlen, -⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i4) (y := 4#usize)
      (by simpa using hi4_le))
    simp only [hw0, hi2, hw1, hw2, hw3, hi4, hi5, hw4, hhlen, lift, bind_ok]
    have hite : ∀ {P : Prop} [Decidable P] {a b : Result (Arrived × Tcp M Bf Rn Rw Ow)},
        a = b → (if P then a else b) = b := fun {P _ a b} h => by by_cases hP : P <;> simp [hP, h]
    apply hite
    rw [find_for_closed hRows sClk n hcl1, bind_ok]
  · simp only [h20, ↓reduceIte]

private theorem take_with_ce_falls_to_general {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (now : U64) :
    Tcp.take_with_ce mem s net bytes syns ce now =
      Tcp.take_general mem s net bytes syns ce now := by
  unfold Tcp.take_with_ce
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact take_falls_to_general hRows s n hcl net bytes syns now
  · simp only [↓reduceIte]

/-! ## The top theorem -/

/-- The translated TCP layer (`FictionetLayerTcp`) meets `rfc/tcp`
(`TcpProtoSpec.HostCalls.form`) in the call form (`Machines.Calls.MeetsRfc`)
from any valid initial state `s₀` with empty owed-reset queue and closed rows. -/
theorem tcp_meets_rfc {M Bf Rn Rw Ow Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hOwed : lawfulOwedN mem)
    (hRows : rowsOkN mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hlen : s₀.owed_len = 0#usize)
    (hcap : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.owed = ok places →
      s₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hrep : s₀.reports_owed = false)
    (hdef : s₀.deferred_mask = 0#u8)
    (hn : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s₀.rows = ok n)
    (hclosed : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s₀.rows i = ok (some row) →
      row.incarnation.state = .Closed ∧ row.owes = false ∧ row.incarnation.timers.wake = seq.FAR) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (Api.none (Tcp M Bf Rn Rw Ow))
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm cfg)
        tcpReadingN
        TcpProtoSpec.maxIpPayload
        tcpBackN
        (fun _ _ => False)
        Rel := by
  obtain ⟨view, has_ref, has_mut⟩ := hOwed
  let lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst := ⟨view, has_ref, has_mut⟩
  have hRows' : RowsLaw mem.fictionet_corelayerRowsSelf_RowsConnInst := hRows
  let cap : Nat := (lw.view s₀.owed).length
  obtain ⟨hstart₀, hcap_add⟩ := hcap (lw.view s₀.owed) (lw.as_ref s₀.owed)
  have hcap_pos : 0 < cap := by omega
  let rfc := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
  let rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf) :=
    tcpReadingN
  let Rel : Tcp M Bf Rn Rw Ow → List (TcpProtoSpec.HostCalls.CallsEv Msg) →
      List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr) → Prop :=
    fun s l h =>
      ∃ q,
        ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n s.rows ∧
        s.reports_owed = false ∧
        (s.deferred_mask = 0#u8 ∨ (s.deferred_mask = DEFERRED_OWED ∧ 0 < s.owed_len.val)) ∧
        QueueMatch lw cap s q ∧
        TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } ∧
        TcpProtoSpec.HostCalls.pendingReports l = some [] ∧
        TcpProtoSpec.HostCalls.NonDecreasing l ∧
        HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) ∧
        Kept rfc rd l h
  have recov : ∀ {l q}, HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) →
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } →
      TcpProtoSpec.HostCalls.pendingReports l = some [] →
      TcpProtoSpec.HostCalls.NonDecreasing l →
      ∀ t, rfc.Recoverable l t := fun hnc hq hprs hnd t =>
    TcpProtoSpec.HostCalls.recoverable_of_hostFinished
      (hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd) hq hprs hnd
      (unmatchedIcmp_of_noConn hnc) (hostThrottle_of_noConn hnc) t
  have allowedOf : ∀ {l q}, HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) →
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } →
      TcpProtoSpec.HostCalls.pendingReports l = some [] →
      TcpProtoSpec.HostCalls.NonDecreasing l →
      rfc.Allowed l := fun hnc hq hprs hnd =>
    ⟨TcpProtoSpec.HostForm.form_finished_allowed
        (hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd),
      ⟨_, hq⟩, ⟨_, hprs⟩, hnd, unmatchedIcmp_of_noConn hnc, hostThrottle_of_noConn hnc⟩
  have hclk_qm : ∀ (s : Tcp M Bf Rn Rw Ow) (q : List TcpProtoSpec.HostCalls.QueuedReply) (now : U64),
      QueueMatch lw cap s q →
      QueueMatch lw cap (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) q := fun s q now hqm => by
    by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
    · simp only [hgt, ↓reduceIte]
      exact
        { cap_eq := hqm.cap_eq, cap_pos := hqm.cap_pos, cap_add := hqm.cap_add,
          start_lt := hqm.start_lt, len_le := hqm.len_le, q_len := hqm.q_len, entry := hqm.entry }
    · simp only [hgt, ↓reduceIte]
      exact hqm
  refine ⟨Rel, ?_, ?_⟩
  · -- Initial state
    refine ⟨[], ⟨hn, hclosed⟩, hrep, Or.inl hdef,
      { cap_eq := rfl, cap_pos := hcap_pos, cap_add := hcap_add, start_lt := hstart₀,
        len_le := by rw [hlen]; simp, q_len := by rw [hlen]; simp,
        entry := fun _ hk => by simp at hk },
      rfl, rfl, .nil, (fun _ hm => by cases hm),
      ⟨TcpProtoSpec.HostCalls.form_allowed_nil, rfl, rfl, .nil, .nil⟩⟩
  · refine
      { kept := fun ⟨_, _, _, _, _, _, _, _, _, hk⟩ => hk
        arrive := fun {s l h} now b hrel =>
          (fun hf => by
            obtain ⟨a, s', ha, hh, hdisj⟩ := hf now b hrel
            rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
            · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
            · exact ⟨a, s', ha, hh, Or.inr h2⟩)
          (?_ : ∀ {s l h} (now : U64)
            (b : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8))), Rel s l h →
            ∃ a s',
              (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive s now b = ok (a, s') ∧
              Hands (fun pu b => ∃ proto, b = fictionet_interface_datagrams.Up.Upward
                (fictionet_interface_datagrams.Upward.Transport proto pu.datagram)) b a ∧
              ((∃ es, Rel s' (l ++ es) (h ++ .below b :: answer a) ∧
                rfc.At (rfc.clock l now) es ∧ OnTime rfc l es (rfc.clock l now) (rfc.clock l now) ∧
                (a = .Held → HeldThen (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) rfc (fun _ _ => False) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
                ∀ x, a = .Up x → ∀ why, (fun _ _ => False) why x → ∃ s'' es',
                  (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).refused s' now why = ok s'' ∧
                  Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
                  rfc.At (rfc.clock (l ++ es) now) es' ∧
                  OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now)) ∨
               (a = .Done ∧ OwesPrepare (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now ∧
                rfc.controlOnly l (rd.below (downs h) (.record b)) ∧
                ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
                rfc.At (rfc.clock l now) es ∧ OnTime rfc l es (rfc.clock l now) (rfc.clock l now))))
        call := fun _ q _ _ => q.elim
        pull := ?_
        header := fun rq _ => nomatch rq
        want := fun _ rq _ => nomatch rq
        prepare := ?_
        unblocked := ?_
        wake := ?_
        progress := ?_ }
    · -- arrive
      intro s l h now b ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hk⟩
      let t : Nat := rfc.clock l now
      have ht_ge : rfc.latest l ≤ t := Nat.le_max_right _ _
      let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
      have hsc : Tcp.step_clock mem s now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, sClk) := by
        rw [TcpLayerStepClock.step_clock_ite]; by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [sClk, hgt]
      have hsClk_rows : sClk.rows = s.rows := by dsimp [sClk]; split <;> rfl
      have hsClk_rep : sClk.reports_owed = s.reports_owed := by dsimp [sClk]; split <;> rfl
      have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by dsimp [sClk]; split <;> rfl
      have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
      have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
      have hcl_clk : ClosedRows mem.fictionet_corelayerRowsSelf_RowsConnInst n sClk.rows :=
        hsClk_rows ▸ hcl
      have hqm_clk : QueueMatch lw cap sClk q := hclk_qm s q now hqm
      have hdef_clk : sClk.deferred_mask = 0#u8 ∨ (sClk.deferred_mask = DEFERRED_OWED ∧ 0 < sClk.owed_len.val) := by
        rw [hsClk_dm, hsClk_len]; exact hdef_s
      cases b with
      | ProbeDue p pn =>
        have harr : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
            mem s now (.ProbeDue p pn) = ok (.Done, sClk) := by
          unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
          dsimp only; rw [hsc, bind_ok]; simp only [uncurry_apply_pair]
        let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
          .unmatchedPath t (toAddrN pn.source) (toAddrN pn.destination) pn.tos.val pn.mtu.val
        have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
          nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
        have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
          unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
          rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
        have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
          unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
          rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
        have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
          rw [TcpProtoSpec.HostCalls.toHostLog_append]
          simpa [ev, TcpProtoSpec.HostCalls.toHostLog] using hnc
        have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.ProbeDue p pn) :: answer .Done) :=
          kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
        exact ⟨.Done, sClk, harr, trivial, Or.inl ⟨[ev],
          ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hk'⟩,
          (fun e he t' ht' => by rw [List.mem_singleton] at he; subst he; cases ht'; rfl),
          (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      | Upward u =>
        cases u with
        | Error proto e =>
          have hrep_e := report_closed hRows' sClk n hcl_clk e
          have harr : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
              mem s now (.Upward (.Error proto e)) = ok (.Done, sClk) := by
            unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
            dsimp only
            rw [hsc, bind_ok]; simp only [uncurry_apply_pair, hrep_e, bind_ok]
          let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .unmatchedIcmp t (erroredN e)
          have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
            nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
          have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
            unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
            rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
          have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
            unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
            rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
          have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
            rw [TcpProtoSpec.HostCalls.toHostLog_append]
            simpa [ev, TcpProtoSpec.HostCalls.toHostLog] using hnc
          have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Error proto e)) :: answer .Done) :=
            kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
          exact ⟨.Done, sClk, harr, trivial, Or.inl ⟨[ev],
            ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hk'⟩,
            (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
            (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        | Transport proto dg =>
          obtain ⟨srcA, dstA, net, haddr, hnet_of, hsrc_eq, hdst_eq, hfam⟩ := dg_addresses_ok dg
          obtain ⟨bytes, hbytes, hbytes_val⟩ := dg_datagram_ok dg
          let syns : Syns := if (dg.directed_broadcast || (match dg.link with
              | .Unicast => false | _ => true)) || (dg.source_directed_broadcast || dg.source_anycast)
            then Syns.Ignored else Syns.Taken
          have hsyns : syns_of dg = ok syns := TcpLayerHost.syns_of_eq dg
          obtain ⟨ce, hce⟩ := ce_of_ok net dg
          let groupDest := dg.directed_broadcast ||
            (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
          have discardGroup (group : groupDest = true) :
              (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                s now (.Upward (.Transport proto dg)) = ok (.Done, sClk) := by
            apply TcpLayerHost.arrive_discard_group mem s now proto dg srcA dstA net haddr hnet_of
            cases net <;> exact group
          have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
              groupDest = false →
              Tcp.take_with_ce mem s net bytes syns ce now = ok (r, s') →
              Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
                mem s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
            intro r s' unicast ht
            apply TcpLayerHost.arrive_take_unicast mem s now proto dg srcA dstA net bytes syns ce r s'
              haddr hnet_of (by cases net <;> exact unicast) hbytes hsyns hce
            cases ce <;> simpa [Tcp.take_with_ce] using ht
          have htwc := take_with_ce_falls_to_general hRows' s n hcl net bytes syns ce now
          have hsrc_dst_net :
              (match toAddrN srcA, toAddrN dstA with
                | .v4 s, .v4 d => TcpProtoSpec.Network.ipv4 d s
                | .v6 s, .v6 d => TcpProtoSpec.Network.ipv6 d s
                | _, _ => TcpProtoSpec.Network.ipv4 0#32 0#32) = netSwap (netOf net) := by
            rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
          have hnet_pair : ∀ (sp dp : UInt16),
              TcpProtoSpec.HostForm.network ⟨⟨toAddrN dstA, dp⟩, ⟨toAddrN srcA, sp⟩⟩ =
                some (netSwap (netOf net)) := by
            intro sp dp
            rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
              simp [TcpProtoSpec.HostForm.network, netSwap, netOf]
          have hbelow_eq :
              rd.below (downs h) (.record (.Upward (.Transport proto dg))) =
                TcpProtoSpec.HostCalls.CallsBelow.host
                  (TcpProtoSpec.HostForm.Below.segment (toAddrN srcA) (toAddrN dstA)
                    { bytes := octsN bytes.val
                      facts :=
                        { segment := ()
                          broadcastDestination :=
                            dg.directed_broadcast ||
                            (match dg.link with | .Unicast => false | _ => true) ||
                            (netSwap (netOf net)).localGroup
                          sourceValid :=
                            !dg.source_directed_broadcast &&
                            !dg.source_anycast &&
                            !(netSwap (netOf net)).remoteGroup
                          sourceUnspecified := TcpProtoSpec.unspecifiedSource (toAddrN srcA)
                          more := false
                          ce :=
                            if dg.packet.val.length < 2 then false
                            else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
                              (((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
                                (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3
                            else ((dg.packet.val.getD 1 0#u8).val % 4) == 3
                          returnRoute := none }
                      ip := { localAddress := toAddrN dstA, ipOptions := [] } }) := by
            dsimp only [rd]
            simp only [← hsrc_eq, ← hdst_eq, hsrc_dst_net, hbytes_val]
            by_cases hc : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.val.length <;> simp [hc]
          let segIn : TcpProtoSpec.SegmentIn :=
            { bytes := octsN bytes.val
              facts :=
                { segment := ()
                  broadcastDestination :=
                    dg.directed_broadcast ||
                    (match dg.link with | .Unicast => false | _ => true) ||
                    (netSwap (netOf net)).localGroup
                  sourceValid :=
                    !dg.source_directed_broadcast &&
                    !dg.source_anycast &&
                    !(netSwap (netOf net)).remoteGroup
                  sourceUnspecified := TcpProtoSpec.unspecifiedSource (toAddrN srcA)
                  more := false
                  ce :=
                    if dg.packet.val.length < 2 then false
                    else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
                      (((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
                        (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3
                    else ((dg.packet.val.getD 1 0#u8).val % 4) == 3
                  returnRoute := none }
              ip := { localAddress := toAddrN dstA, ipOptions := [] } }
          obtain ⟨decR, hdec, hdec_post⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
          cases decR with
          | Err decErr =>
            have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Dropped, sClk) := by
              unfold Tcp.take_general; rw [hsc, bind_ok]; simp only [uncurry_apply_pair, hdec, bind_ok]
            have harr : (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                s now (.Upward (.Transport proto dg)) = ok (.Done, sClk) := by
              cases group : groupDest
              · exact htake_arr .Dropped sClk group (htwc.trans htg)
              · exact discardGroup group
            obtain ⟨errSpec, hrec_raw⟩ := hdec_post
            have hrec_raw' : TcpProtoSpec.Received (netOf net) (octsN bytes.val) (.drop errSpec) := by
              cases net <;> exact hrec_raw
            have hrec := received_swap (netOf net) (octsN bytes.val) (.drop errSpec) hrec_raw'
            let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
              .host (.discarded t (toAddrN srcA) (toAddrN dstA) segIn errSpec)
            have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
              nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
            have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
              unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
              rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
            have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
              unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
              rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
            have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
              rw [TcpProtoSpec.HostCalls.toHostLog_append]
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hnc x hx
              · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                subst hx
                exact ⟨trivial, rfl, netSwap (netOf net), hnet_pair _ _, hrec⟩
            have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
              kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                      TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, segIn])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                      tookAbove, answer])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                      ups, answer])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                      downs, answer])
            exact ⟨.Done, sClk, harr, trivial, Or.inl ⟨[ev],
              ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hk'⟩,
              (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
              (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
          | Ok decoded =>
            obtain ⟨seg, hrec_raw, hseg_hdr, hseg_data⟩ := hdec_post
            have hrec_raw' : TcpProtoSpec.Received (netOf net) (octsN bytes.val) (.accept seg) := by
              cases net <;> exact hrec_raw
            have hrec := received_swap (netOf net) (octsN bytes.val) (.accept seg) hrec_raw'
            have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
              have h1 := hrec_raw'.2.2.2.1
              rw [← hrec_raw'.2.2.2.2.2.1, hseg_hdr] at h1
              simpa [Slice.length] using h1
            obtain ⟨sg, hsg⟩ : ∃ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg := by
              unfold arrive.seg_of
              have hcast_do : (UScalar.cast .Usize decoded.fields.data_offset).val =
                  decoded.fields.data_offset.val := by
                rw [UScalar.cast_val_eq]
                have hb := decoded.fields.data_offset.hBounds
                rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h] at hb ⊢; try omega)
              have hdo4 : 4 * (UScalar.cast .Usize decoded.fields.data_offset).val ≤ UScalar.max .Usize := by
                rw [usize_max_eq, hcast_do]
                have := bytes.property; simp only [Slice.length] at h4do; omega
              obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
                (UScalar.mul_spec (x := 4#usize) (y := UScalar.cast .Usize decoded.fields.data_offset)
                  (by simpa using hdo4))
              have hle_b : i1.val ≤ (Slice.len bytes).val := by
                rw [Slice.len_val, hi1v, hcast_do]; simp; omega
              obtain ⟨i2, hi2, -⟩ := ok_of_spec
                (UScalar.sub_spec (x := Slice.len bytes) (y := i1) hle_b)
              simp only [lift, bind_ok, hi1, hi2]
              cases decoded.options.timestamps <;> simp [bind_ok]
            obtain ⟨gseq, gack, gfl, -, -, gtext, -, -⟩ :=
              TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
            have hseg_seq : seg.header.seq = UInt32.ofNat sg.seq.val := by rw [hseg_hdr, gseq]
            have hseg_ack : seg.header.ack = UInt32.ofNat sg.ack.val := by rw [hseg_hdr, gack]
            have hseg_flags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by rw [hseg_hdr, gfl]
            have hseg_text : sg.text.val = seg.data.length := by
              rw [gtext, Slice.len_val, hseg_data, List.length_map, List.length_drop]
            have htext_lt : sg.text.val < 4294967296 := by
              have hmx := hrec_raw'.2.1
              have hle : TcpProtoSpec.maxSegmentLen (netOf net) ≤ TcpProtoSpec.maxIpPayload := by
                cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen, TcpProtoSpec.maxIpPayload]
              unfold TcpProtoSpec.maxIpPayload at hle
              have hlen_tb : (octsN bytes.val).length = bytes.val.length := List.length_map ..
              rw [hlen_tb] at hmx
              rw [hseg_text, hseg_data, List.length_map, List.length_drop]
              omega
            let arr : TcpProtoSpec.HostForm.Arriving :=
              { source := toAddrN srcA, destination := toAddrN dstA, s := segIn, seg := seg }
            have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, hrec⟩
            obtain ⟨syns', hsyns', hign⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg hseg_flags
            rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
            have hign' : syn_ignored sg.flags syns net = ok (TcpProtoSpec.discardsSyn arr.arrival) := by
              rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> exact hign
            have groupEq : TcpProtoSpec.discardsBroadcast arr.arrival = groupDest := rfl
            cases ingress : TcpProtoSpec.Lookup.discardsIngress arr.arrival with
            | true =>
              have harr : (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                  s now (.Upward (.Transport proto dg)) = ok (.Done, sClk) := by
                cases group : groupDest
                · have hdisc : TcpProtoSpec.discardsSyn arr.arrival = true := by
                    simpa [TcpProtoSpec.Lookup.discardsIngress, groupEq, group] using ingress
                  rw [hdisc] at hign'
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Ignored, sClk) := by
                    unfold Tcp.take_general
                    rw [hsc, bind_ok]; simp only [uncurry_apply_pair, hdec, bind_ok]
                    rw [hsg, bind_ok, hign', bind_ok]; rfl
                  exact htake_arr .Ignored sClk group (htwc.trans htg)
                · exact discardGroup group
              let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .host (.ignored t arr)
              have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
              have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
                unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
              have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
              have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                rw [TcpProtoSpec.HostCalls.toHostLog_append]
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hnc x hx
                · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                  subst hx
                  exact ⟨trivial, rfl, hacc, ingress⟩
              have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                        TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, arr, segIn])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                        tookAbove, answer])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                        ups, answer])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                        downs, answer])
              exact ⟨.Done, sClk, harr, trivial, Or.inl ⟨[ev],
                ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hk'⟩,
                (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
            | false =>
              obtain ⟨broadcast, hdisc⟩ := Bool.or_eq_false_iff.mp ingress
              have unicast := groupEq.symm.trans broadcast
              rw [hdisc] at hign'
              let ts_p : Bool := sg.stamps.isSome
              let ts_e : U32 := match sg.stamps with | none => 0#u32 | some p => p.1
              have hfind := find_for_closed hRows' sClk n hcl_clk net
                decoded.fields.source_port decoded.fields.destination_port
              by_cases hfull : s.owed_len.val = cap
              · -- Closed-port queue full: Untaken + OwesPrepare + controlOnly (Form 2 Option C)
                have heq_full : sClk.owed_len = Slice.len (lw.view sClk.owed) :=
                  UScalar.eq_of_val_eq (by rw [Slice.len_val, hqm_clk.cap_eq, hsClk_len]; exact hfull)
                have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Untaken, sClk) := by
                  unfold Tcp.take_general
                  rw [hsc, bind_ok]; simp only [uncurry_apply_pair, hdec, bind_ok]
                  rw [hsg, bind_ok, hign', bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rcases hst : sg.stamps with _ | ⟨v, e⟩ <;>
                    simp only [bind_ok, uncurry_apply_pair, hfind, lw.as_ref, heq_full, ↓reduceIte]
                have hpos : s.owed_len > 0#usize := by
                  show (0#usize).val < s.owed_len.val; simp; have := hqm.cap_pos; omega
                have hdm : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED :=
                  hdef_s.imp id And.left
                have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
                have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
                  rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
                obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
                have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
                  simpa [hsClk_owed, hsClk_start] using ho
                obtain ⟨t', dm', da', hclen, -, -⟩ :=
                  choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s hdm
                obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
                have howes : OwesPrepare
                    (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
                      mem) s now := by
                  refine ⟨{ len := owedLen o, requested := rq, least := 0#usize },
                    { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }, ?_⟩
                  show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
                  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                  change Tcp.choose_len mem s now =
                    ok (some (owedLen o),
                      { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) at hclen
                  simp only [hclen, bind_ok, uncurry, lw.as_ref, ho, hrq]
                have harr := htake_arr .Untaken sClk unicast (htwc.trans htg)
                have hctrl : rfc.controlOnly l (rd.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
                  rw [hbelow_eq]
                  obtain ⟨cs, hreads, -⟩ := hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd
                  refine ⟨cs, hreads, Or.inl ⟨?_, ?_⟩⟩ <;>
                    simp [TcpProtoSpec.HostForm.held, names_nil_of_noConn hnc]
                have hk' : Kept rfc rd (l ++ []) (h ++ [.offered (.Upward (.Transport proto dg))]) :=
                  kept_step cfgOf secret tolPpm cfg hk (by rw [List.append_nil]; exact hk.allowed)
                    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs])
                refine ⟨.Done, sClk, harr, trivial, Or.inr ⟨rfl, howes, hctrl, [], ?_,
                  (fun _ he => by cases he),
                  (fun _ => by rw [List.append_nil]; exact recov hnc hoq hprs hnd _)⟩⟩
                rw [List.append_nil] at hk' ⊢
                exact ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq, hprs, hnd, hnc, hk'⟩
              · have hlt_cap : sClk.owed_len.val < cap := by have := hqm_clk.len_le; rw [hsClk_len] at *; omega
                have hne_full : ¬ (sClk.owed_len = Slice.len (lw.view sClk.owed)) := fun e => by
                  have := congrArg UScalar.val e; rw [Slice.len_val, hqm_clk.cap_eq] at this; omega
                obtain ⟨ends, hends⟩ : ∃ ends, ends_of net decoded.fields.source_port
                    decoded.fields.destination_port = ok ends := by
                  cases net <;> exact ⟨_, rfl⟩
                have hends_net : netOf ends.network = netSwap (netOf net) := by
                  cases net <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_dest : arr.destination = localAddrOf ends.network := by
                  rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
                    unfold ends_of at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_src : arr.source = remoteAddrOf ends.network := by
                  rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
                    unfold ends_of at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_ports : UInt16.ofNat ends.local_port.val = seg.header.dstPort ∧
                    UInt16.ofNat ends.remote_port.val = seg.header.srcPort := by
                  cases net <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;>
                    simp [hseg_hdr]
                obtain ⟨rep, hrep_fn, hrf_rst, hrf_ack, hrf_noack⟩ :=
                  TcpLayerDispatch.reset_for_spec sg seg hseg_seq hseg_flags hseg_text htext_lt
                by_cases hrep_none : rep = .None
                · subst hrep_none
                  obtain ⟨s', howe, hqm', hrows', hrep', hdef'⟩ :=
                    owe_none_spec lw hqm_clk hlt_cap ends ts_p 0#u32 ts_e
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Closed, s') := by
                    unfold Tcp.take_general
                    rw [hsc, bind_ok]; simp only [uncurry_apply_pair, hdec, bind_ok]
                    rw [hsg, bind_ok, hign', bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases hst : sg.stamps with _ | ⟨v, e⟩ <;>
                      simp only [ts_p, ts_e, hst, Option.isSome_none, Option.isSome_some] at howe <;>
                      simp only [bind_ok, uncurry_apply_pair, hfind, lw.as_ref, hne_full,
                        hends, Bool.false_eq_true, ↓reduceIte] <;>
                      (have hsg_eta : { sg with stamps := sg.stamps } = sg := rfl
                       rw [← hst, hsg_eta, hrep_fn, bind_ok, howe, bind_ok])
                  have harr := htake_arr .Closed s' unicast (htwc.trans htg)
                  have hrst_true : seg.header.flags.rst = true := by
                    cases hr : seg.header.flags.rst with
                    | true => rfl
                    | false =>
                      exfalso
                      cases ha : seg.header.flags.ack with
                      | true => cases hrf_ack hr ha
                      | false => obtain ⟨a, heq, -⟩ := hrf_noack hr ha; cases heq
                  have hcl_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
                    simp [TcpProtoSpec.ClosedOk, TcpProtoSpec.HostForm.Arriving.arrival, arr, hdisc, hrst_true]
                  let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .host (.closed t arr none)
                  have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                    nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
                  have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
                    unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                    rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
                  have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                    unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                    rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
                  have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                    rw [TcpProtoSpec.HostCalls.toHostLog_append]
                    intro x hx
                    rcases List.mem_append.mp hx with hx | hx
                    · exact hnc x hx
                    · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                      subst hx
                      exact ⟨trivial, rfl, hacc, trivial,
                        ⟨by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names],
                         by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names], hcl_ok⟩⟩
                  have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                    kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                            TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, arr, segIn])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                            tookAbove, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                            ups, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                            downs, answer])
                  exact ⟨.Done, s', harr, trivial, Or.inl ⟨[ev],
                    ⟨q, hrows' ▸ hcl_clk, hrep'.trans (hsClk_rep.trans hrep_s),
                      hdef_clk.imp (fun h => hdef'.trans h)
                        (fun ⟨h1, h2⟩ => ⟨hdef'.trans h1, by have := hqm_clk.q_len; have := hqm'.q_len; omega⟩),
                      hqm', hoq', hprs', hnd', hnc', hk'⟩,
                    (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                    (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
                · have hrst_false : seg.header.flags.rst = false := by
                    cases hr : seg.header.flags.rst with
                    | false => rfl
                    | true => exact absurd (hrf_rst hr) hrep_none
                  obtain ⟨s', o, howe, ho_ends, ho_rep, hqm', hrows', hrep', hdef'⟩ :=
                    owe_push_spec lw hqm_clk hlt_cap ends rep hrep_none ts_p 0#u32 ts_e arr hends_dest hends_src
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Closed, s') := by
                    unfold Tcp.take_general
                    rw [hsc, bind_ok]; simp only [uncurry_apply_pair, hdec, bind_ok]
                    rw [hsg, bind_ok, hign', bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases hst : sg.stamps with _ | ⟨v, e⟩ <;>
                      simp only [ts_p, ts_e, hst, Option.isSome_none, Option.isSome_some] at howe <;>
                      simp only [bind_ok, uncurry_apply_pair, hfind, lw.as_ref, hne_full,
                        hends, Bool.false_eq_true, ↓reduceIte] <;>
                      (have hsg_eta : { sg with stamps := sg.stamps } = sg := rfl
                       rw [← hst, hsg_eta, hrep_fn, bind_ok, howe, bind_ok])
                  have harr := htake_arr .Closed s' unicast (htwc.trans htg)
                  have hrep_ok : TcpProtoSpec.HostForm.ReplyOk arr (some (owedSentSeg o, owedBytes o)) :=
                    ⟨netOf o.ends.network, by rw [ho_ends, hends_net]; exact hnet_pair _ _, owed_encodes o⟩
                  have hrst_ok : TcpProtoSpec.RstFormOk seg (owedSentSeg o) :=
                    owed_rstFormOk sg seg rep o hseg_seq hseg_ack hseg_flags hseg_text htext_lt
                      hrst_false hrep_fn (by rw [ho_ends]; exact hends_ports)
                      (by cases rep <;> exact ho_rep)
                  have hcl_ok : TcpProtoSpec.ClosedOk arr.arrival (some (owedSentSeg o)) := by
                    rw [TcpProtoSpec.ClosedOk, hdisc, broadcast]
                    simp only [TcpProtoSpec.HostForm.Arriving.arrival, arr, hrst_false,
                      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨owedSentSeg o, rfl, hrst_ok⟩
                  let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
                    .closedOwe t arr (owedSentSeg o) (owedBytes o)
                  have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                    nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
                  have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) =
                      some { replies := q ++ [.reply arr (owedSentSeg o) (owedBytes o)], aborts := [] } := by
                    unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                    rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]
                    rfl
                  have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                    unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                    rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
                  have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                    rw [TcpProtoSpec.HostCalls.toHostLog_append]
                    intro x hx
                    rcases List.mem_append.mp hx with hx | hx
                    · exact hnc x hx
                    · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                      subst hx
                      exact ⟨trivial, rfl, hacc, hrep_ok,
                        ⟨by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names],
                         by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names], hcl_ok⟩⟩
                  have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                    kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, answer,
                            hbelow_eq, arr, segIn])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
                  exact ⟨.Done, s', harr, trivial, Or.inl ⟨[ev],
                    ⟨q ++ [.reply arr (owedSentSeg o) (owedBytes o)],
                      hrows' ▸ hcl_clk, hrep'.trans (hsClk_rep.trans hrep_s),
                      hdef_clk.imp (fun h => hdef'.trans h)
                        (fun ⟨h1, _⟩ => ⟨hdef'.trans h1, by have := hqm'.q_len; simp at this; omega⟩),
                      hqm', hoq', hprs', hnd', hnc', hk'⟩,
                    (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                    (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · -- pull
      intro s l h now ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hk⟩
      have hpull : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
          mem s now = ok (.Nothing, s) := by
        unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        simp [hrep_s]
      refine ⟨.Nothing, s, [], hpull, ?_, (fun _ he => by cases he),
        (fun _ => by rw [List.append_nil]; exact recov hnc hoq hprs hnd _),
        (fun _ h => by cases h)⟩
      rw [List.append_nil, show pulled (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit)
        (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Empty) (A := Empty) (N := Nr) .Nothing = [] from rfl,
        List.append_nil]
      exact ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hk⟩
    · -- prepare
      intro s l h now ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hk⟩
      cases q with
      | nil =>
        have hlen0 : s.owed_len = 0#usize := UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
        have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
        have hdef0 : s.deferred_mask = 0#u8 :=
          hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
        let at0 : Usize := if s.turn < n then s.turn else 0#usize
        have hat0 : 0 < n.val → at0.val < n.val := by
          intro hpos
          simp only [at0]
          split
          · rename_i hlt; exact hlt
          · simp; exact hpos
        obtain ⟨t', hloop, hcl'⟩ := choose_len_loop1_closed hRows' n (TcpLayerStepClock.clockAt now) n.val s at0 0#usize
          (by simp) (by simpa using hat0) hcl
        have hclen : Tcp.choose_len mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
          unfold Tcp.choose_len
          rw [TcpLayerStepClock.clock_at_eq, bind_ok]
          simp only [hnotpos, hdef0, decide_false, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
          have hcond : (if s.turn < n then ok s.turn else ok 0#usize) = ok at0 := by
            simp only [at0]; split <;> rfl
          rw [hcond, bind_ok, hloop]
          simp [hdef0]
        let s1 : Tcp M Bf Rn Rw Ow := { s with rows := t', prepared := .Nothing }
        have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            mem s now = ok (none, s1) := by
          unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          simp only [hclen, bind_ok, uncurry, s1]
        have hqm1 : QueueMatch lw cap s1 [] :=
          { cap_eq := hqm.cap_eq, cap_pos := hqm.cap_pos, cap_add := hqm.cap_add,
            start_lt := hqm.start_lt, len_le := hqm.len_le, q_len := hqm.q_len,
            entry := hqm.entry }
        refine ⟨none, s1, [], hprep, ?_, (fun _ he => by cases he),
          (fun _ h => by cases h),
          fun _ => ⟨fun _ => by rw [List.append_nil]; exact recov hnc hoq hprs hnd _,
            fun _ => ⟨fun _ _ _ hdue => hdue, fun _ _ _ _ => ?_⟩⟩⟩
        · rw [List.append_nil]
          exact ⟨[], hcl', hrep_s, Or.inl hdef0, hqm1, hoq, hprs, hnd, hnc, hk⟩
        · rw [List.append_nil]
          obtain ⟨cs, hreads, -, -⟩ := hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd
          have hnames := names_nil_of_noConn hnc
          exact ⟨⟨cs, hreads,
            (fun nm hm => by rw [hnames] at hm; cases hm),
            (fun nm hm => by rw [hnames] at hm; cases hm)⟩, hoq, hprs, hnd,
            unmatchedIcmp_of_noConn hnc, hostThrottle_of_noConn hnc⟩
      | cons head rest =>
        have h0_raw := hqm.entry 0 (by simp)
        obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
        simp only [List.getElem_cons_zero] at hhead_eq
        subst hhead_eq
        have hpos : s.owed_len > 0#usize := by
          have := hqm.q_len; simp at this
          show (0#usize).val < s.owed_len.val; simp; omega
        have hdm : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED :=
          hdef_s.imp id And.left
        let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
        have hsClk_rep : sClk.reports_owed = s.reports_owed := by dsimp [sClk]; split <;> rfl
        have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
        have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
        have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
        have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
        have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
          rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
        obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
        have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
          simpa [hsClk_owed, hsClk_start] using ho
        obtain ⟨t', dm', da', hclen, hcl', hdm'⟩ :=
          choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s hdm
        obtain ⟨rq, hrq, hrq_src, hrq_dst, hrq_proto, hrq_len⟩ := send_of_owed_facts o
        have h0' := hqm_clk.entry 0 (by simp)
        have hmod0 : (sClk.owed_start.val + 0) % cap = sClk.owed_start.val := by
          simp [Nat.mod_eq_of_lt hqm_clk.start_lt]
        simp only [List.getElem_cons_zero, hmod0, ← hov] at h0'
        obtain ⟨a', r', bs', hq0', h01, h02, h03, h04⟩ := h0'
        cases hq0'
        have h0 : r = owedSentSeg o ∧ bs = owedBytes o ∧
            a.destination = localAddrOf o.ends.network ∧ a.source = remoteAddrOf o.ends.network :=
          ⟨h01, h02, h03, h04⟩
        let hd : fictionet_core.layer.Header Rd :=
          { len := owedLen o, requested := rq, least := 0#usize }
        let s1 : Tcp M Bf Rn Rw Ow :=
          { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
        have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
          rw [TcpLayerStepClock.step_clock_ite]
          by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
          · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
            simp [s1, sClk, hgt, hnot]
          · simp [s1, sClk, hgt]
        have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            mem s now = ok (some hd, s1) := by
          unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
          simp only [hclen, bind_ok, uncurry, s1, hd, lw.as_ref, ho, hrq]
        have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
          { cap_eq := hqm_clk.cap_eq, cap_pos := hqm_clk.cap_pos, cap_add := hqm_clk.cap_add,
            start_lt := hqm_clk.start_lt, len_le := hqm_clk.len_le, q_len := hqm_clk.q_len,
            entry := hqm_clk.entry }
        have hclr : (dm' &&& ~~~DEFERRED_OWED) = 0#u8 := by
          rcases hdm' with rfl | rfl <;> (unfold DEFERRED_OWED; decide)
        have hset : (dm' ||| DEFERRED_OWED) = DEFERRED_OWED := by
          rcases hdm' with rfl | rfl <;> (unfold DEFERRED_OWED; decide)
        have hpos1 : 0 < s1.owed_len.val := by dsimp [s1]; rw [hsClk_len]; exact hpos
        refine ⟨some hd, s1, [], hprep, ?_, (fun _ he => by cases he),
          fun hd' hhd => ?_, fun h => by cases h⟩
        · rw [List.append_nil]
          exact ⟨.reply a r bs :: rest, hcl', hsClk_rep.trans hrep_s,
            hdm'.imp id (fun h => ⟨h, hpos1⟩), hqm1, hoq, hprs, hnd, hnc, hk⟩
        · obtain rfl := Option.some.inj hhd
          have hhd_len : hd.len.val = (owedLen o).val := rfl
          have hhd_le : hd.len.val ≤ TcpProtoSpec.maxIpPayload := by
            cases hts : o.ts_present <;>
              simp [hd, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN, TcpProtoSpec.maxIpPayload]
          refine ⟨hhd_le, trivial, (fun _ => by rw [List.append_nil]; exact recov hnc hoq hprs hnd _),
            ?_, ?_, ?_⟩
          · -- emit
            intro out hout
            rw [hhd_len] at hout
            obtain ⟨o', s2, htake, hr_eq, hbs_eq, ha_dest, ha_src, hqm2, hrows2, hrep2, hdef2⟩ :=
              take_owed_pop_spec lw hqm1
            have ho_eq : o' = o := by
              unfold Tcp.take_owed at htake
              dsimp only [s1] at htake
              rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
              obtain ⟨_, _, htake⟩ := bind_ok_inv htake
              obtain ⟨_, _, htake⟩ := bind_ok_inv htake
              simp only [lift, bind_ok] at htake
              split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
            subst o'
            obtain ⟨out', hwr, hout'_len, hout'_octs, -⟩ := owed_write_spec o out hout
            have hwrite_reset : Tcp.write_reset mem s1 out = ok (s2, out') := by
              unfold Tcp.write_reset
              rw [htake, bind_ok]
              cases hts : o.ts_present <;>
                simp only [hts, Bool.false_eq_true, ↓reduceIte, fixed_len_add_12, owedLen,
                  fictionet_proto_tcp.segment.Summary.absent, lift, bind_ok, uncurry, uncurry_apply_pair] at hwr ⊢ <;>
                (rw [hwr]; simp only [bind_ok, uncurry_apply_pair])
            let s3 : Tcp M Bf Rn Rw Ow := { s2 with prepared := .Nothing }
            have hemit : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
                mem s1 now out = ok (s3, out') := by
              unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
                Tcp.write_chosen
              rw [hs1_sc, bind_ok]
              simp [s1, s3, hwrite_reset]
            let t' : Nat := rfc.clock (l ++ []) now
            let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .sendReply t' a r bs
            have ht'_ge : rfc.latest (l ++ []) ≤ t' := Nat.le_max_right _ _
            have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [] ++ [ev]) := by
              rw [List.append_nil] at ht'_ge ⊢
              exact nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht'_ge
            have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [] ++ [ev]) =
                some { replies := rest, aborts := [] } := by
              rw [List.append_nil]
              unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
              rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]
              simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
            have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [] ++ [ev]) = some [] := by
              rw [List.append_nil]
              unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
              rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
            have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [] ++ [ev])) := by
              rw [List.append_nil, TcpProtoSpec.HostCalls.toHostLog_append]
              simpa [TcpProtoSpec.HostCalls.toHostLog, ev] using hnc
            have hdown_ok : rd.down (.unit hd.requested out'.val) (.reply a.destination a.source bs) := by
              refine ⟨?_, ?_, hrq_proto, ?_, ?_⟩
              · rw [hrq_src, ha_dest]
              · rw [hrq_dst, ha_src]
              · rw [hrq_len]; exact hout'_len.symm
              · rw [hout'_octs, hbs_eq]
            have hk' : Kept rfc rd (l ++ [] ++ [ev]) (h ++ [.down (.unit hd.requested out'.val)]) := by
              rw [List.append_nil] at hnd' hoq' hprs' hnc' ⊢
              exact kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs]; exact hdown_ok)
            have hqm3 : QueueMatch lw cap s3 rest :=
              { cap_eq := hqm2.cap_eq, cap_pos := hqm2.cap_pos, cap_add := hqm2.cap_add,
                start_lt := hqm2.start_lt, len_le := hqm2.len_le, q_len := hqm2.q_len,
                entry := hqm2.entry }
            exact ⟨s3, out', [ev], hemit, by rw [hhd_len]; exact hout'_len,
              ⟨rest, hrows2 ▸ hcl', hrep2.trans (hsClk_rep.trans hrep_s),
                Or.inl (hdef2.trans hclr), hqm3, hoq', hprs', hnd', hnc', hk'⟩,
              (fun e' he' t'' ht'' => by rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl),
              (fun _ => recov hnc' hoq' hprs' hnd' _)⟩
          · -- unsent
            intro f
            obtain ⟨o', s2, htake, hr_eq, hbs_eq, ha_dest, ha_src, hqm2, hrows2, hrep2, hdef2⟩ :=
              take_owed_pop_spec lw hqm1
            have ho_eq : o' = o := by
              unfold Tcp.take_owed at htake
              dsimp only [s1] at htake
              rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
              obtain ⟨_, _, htake⟩ := bind_ok_inv htake
              obtain ⟨_, _, htake⟩ := bind_ok_inv htake
              simp only [lift, bind_ok] at htake
              split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
            subst ho_eq
            let s3 : Tcp M Bf Rn Rw Ow := { s2 with prepared := .Nothing }
            have huns : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
                mem s1 now f = ok s3 := by
              change Tcp.unsent_chosen mem s1 now = _
              unfold Tcp.unsent_chosen
              rw [hs1_sc, bind_ok]
              simp [s1, s3, htake]
            let t' : Nat := rfc.clock (l ++ []) now
            let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .unsentReply t' a r bs (ipRefusalN f)
            have ht'_ge : rfc.latest (l ++ []) ≤ t' := Nat.le_max_right _ _
            have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [] ++ [ev]) := by
              rw [List.append_nil] at ht'_ge ⊢
              exact nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht'_ge
            have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [] ++ [ev]) =
                some { replies := rest, aborts := [] } := by
              rw [List.append_nil]
              unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
              rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]
              simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
            have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [] ++ [ev]) = some [] := by
              rw [List.append_nil]
              unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
              rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
            have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [] ++ [ev])) := by
              rw [List.append_nil, TcpProtoSpec.HostCalls.toHostLog_append]
              simpa [TcpProtoSpec.HostCalls.toHostLog, ev] using hnc
            have hdown_ok : rd.down (.request hd.requested) (.reply a.destination a.source bs) := by
              refine ⟨?_, ?_, hrq_proto, ?_⟩
              · rw [hrq_src, ha_dest]
              · rw [hrq_dst, ha_src]
              · rw [hrq_len, hbs_eq, owedBytes_len]
            have hk' : Kept rfc rd (l ++ [] ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) := by
              rw [List.append_nil] at hnd' hoq' hprs' hnc' ⊢
              exact kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs]; exact hdown_ok)
            have hqm3 : QueueMatch lw cap s3 rest :=
              { cap_eq := hqm2.cap_eq, cap_pos := hqm2.cap_pos, cap_add := hqm2.cap_add,
                start_lt := hqm2.start_lt, len_le := hqm2.len_le, q_len := hqm2.q_len,
                entry := hqm2.entry }
            exact ⟨s3, [ev], huns,
              ⟨rest, hrows2 ▸ hcl', hrep2.trans (hsClk_rep.trans hrep_s),
                Or.inl (hdef2.trans hclr), hqm3, hoq', hprs', hnd', hnc', hk'⟩,
              (fun e' he' t'' ht'' => by rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl),
              (fun _ => recov hnc' hoq' hprs' hnd' _)⟩
          · -- deferred: marks DEFERRED_OWED and records deferred_at := eff
            let eff : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
            let s3 : Tcp M Bf Rn Rw Ow :=
              { s1 with prepared := .Nothing, deferred_mask := DEFERRED_OWED, deferred_at := eff }
            have hdef_call : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
                mem s1 now = ok s3 := by
              unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
                Tcp.deferred_chosen
              rw [hs1_sc, bind_ok]
              simp [s1, s3, eff, hset, lift]
            have hqm3 : QueueMatch lw cap s3 (.reply a r bs :: rest) :=
              { cap_eq := hqm1.cap_eq, cap_pos := hqm1.cap_pos, cap_add := hqm1.cap_add,
                start_lt := hqm1.start_lt, len_le := hqm1.len_le, q_len := hqm1.q_len,
                entry := hqm1.entry }
            refine ⟨s3, [], hdef_call, ?_, (fun _ he => by cases he),
              (fun _ => by simp only [List.append_nil]; exact recov hnc hoq hprs hnd _)⟩
            simp only [List.append_nil]
            exact ⟨.reply a r bs :: rest, hcl', hsClk_rep.trans hrep_s,
              Or.inr ⟨rfl, hpos1⟩, hqm3, hoq, hprs, hnd, hnc, hk⟩
    · -- unblocked
      intro s l h ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hk⟩
      rcases hdef_s with hdm0 | ⟨hdmo, hpos⟩
      · refine ⟨s, ?_, q, hcl, hrep_s, Or.inl hdm0, hqm, hoq, hprs, hnd, hnc, hk⟩
        show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s
        unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        simp [hdm0]
      · have hne0 : (DEFERRED_OWED != 0#u8) = true := by unfold DEFERRED_OWED; decide
        have hmor : (DEFERRED_OWED &&& DEFERRED_ROWS) = 0#u8 := by
          unfold DEFERRED_OWED DEFERRED_ROWS; decide
        let s1 : Tcp M Bf Rn Rw Ow := { s with deferred_mask := 0#u8, deferred_at := seq.FAR }
        have hunb : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
            mem s = ok s1 := by
          unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
            Tcp.clear_deferred
          simp [s1, hdmo, hne0, hmor, lift]
        have hqm1 : QueueMatch lw cap s1 q :=
          { cap_eq := hqm.cap_eq, cap_pos := hqm.cap_pos, cap_add := hqm.cap_add,
            start_lt := hqm.start_lt, len_le := hqm.len_le, q_len := hqm.q_len,
            entry := hqm.entry }
        exact ⟨s1, hunb, q, hcl, hrep_s, Or.inl rfl, hqm1, hoq, hprs, hnd, hnc, hk⟩
    · -- wake
      intro s l h ⟨q, hcl, _, hdef_s, hqm, hoq, hprs, hnd, hnc, _⟩
      have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by unfold DEFERRED_OWED; decide
      by_cases hpos : s.owed_len > 0#usize
      · rcases hdef_s with hdm0 | ⟨hdmo, _⟩
        · have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok 0#u64 := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp.earliest
            simp [hpos, hdm0, hm0, lift]
          exact ⟨0#u64, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
        · have hmoo : (DEFERRED_OWED &&& DEFERRED_OWED) = DEFERRED_OWED := by
            unfold DEFERRED_OWED; decide
          have hne0 : (DEFERRED_OWED != 0#u8) = true := by unfold DEFERRED_OWED; decide
          have hne0' : ¬ (DEFERRED_OWED = 0#u8) := by unfold DEFERRED_OWED; decide
          obtain ⟨w, hw_ed⟩ := earliest_deferred_closed hRows' s n hcl hpos hdmo
          have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp.earliest
            simp only [hdmo, hmoo, hne0, hne0', decide_false, lift, bind_ok, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, hw_ed]
          exact ⟨w, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
      · have hdef0 : s.deferred_mask = 0#u8 :=
          hdef_s.resolve_right (fun ⟨_, h⟩ => hpos h)
        have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok seq.FAR := by
          unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp.earliest
          simp only [hpos, hdef0, hm0, lift, bind_ok, decide_false, Bool.false_and,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcl.1]
          simpa [hdef0, TcpLayerHostWalks.walk] using earliest_loop_closed hRows' s n hcl n.val 0#usize (by simp)
        exact ⟨seq.FAR, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
    · -- progress
      refine ⟨fun _ => 0, fun s => s.owed_len.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- pull = .Taken impossible while reports_owed = false
        intro s l h now s' ⟨_, _, hrep_s, _, _, _, _, _, _, _⟩ hpull
        have hpull' : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
            mem s now = ok (.Nothing, s) := by
          unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
          simp [hrep_s]
        have hpull0 : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
            mem s now = ok (.Taken, s') := hpull
        rw [hpull'] at hpull0
        simp only [Result.ok.injEq, Prod.mk.injEq] at hpull0
        cases hpull0.1
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · -- prepare = none ∧ pull = .Nothing ⇒ wake = seq.FAR = U64.max
        intro s l h now s' s'' w ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _⟩ hprep _ hwake hne _
        cases q with
        | nil =>
          have hlen0 : s.owed_len = 0#usize :=
            UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
          have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
          have hdef0 : s.deferred_mask = 0#u8 :=
            hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
          let at0 : Usize := if s.turn < n then s.turn else 0#usize
          have hat0 : 0 < n.val → at0.val < n.val := by
            intro hpos; simp only [at0]; split
            · rename_i hlt; exact hlt
            · simp; exact hpos
          obtain ⟨t', hloop, hcl'⟩ := choose_len_loop1_closed hRows' n (TcpLayerStepClock.clockAt now) n.val s at0 0#usize
            (by simp) (by simpa using hat0) hcl
          have hclen : Tcp.choose_len mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
            unfold Tcp.choose_len
            rw [TcpLayerStepClock.clock_at_eq, bind_ok]
            simp only [hnotpos, hdef0, decide_false, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
            have hcond : (if s.turn < n then ok s.turn else ok 0#usize) = ok at0 := by
              simp only [at0]; split <;> rfl
            rw [hcond, bind_ok, hloop]; simp [hdef0]
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            simp only [hclen, bind_ok, uncurry]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, s') := hprep
          rw [hprep'] at hprep0
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
          have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by unfold DEFERRED_OWED; decide
          have hw' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              mem { s with rows := t', prepared := .Nothing } = ok seq.FAR := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp.earliest
            simp only [hnotpos, hdef0, hm0, lift, bind_ok, decide_false, Bool.false_and,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcl'.1]
            simpa [hdef0, TcpLayerHostWalks.walk] using earliest_loop_closed hRows' { s with rows := t', prepared := .Nothing }
              n hcl' n.val 0#usize (by simp)
          have hw0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              mem { s with rows := t', prepared := .Nothing } = ok w := hwake
          rw [hw'] at hw0
          obtain rfl := ok_inj hw0
          exact absurd (by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]) hne
        | cons head rest =>
          let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
          have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
          have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
          have hqm_clk : QueueMatch lw cap sClk (head :: rest) := hclk_qm s _ now hqm
          have hpos : s.owed_len > 0#usize := by
            have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
          have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
            rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
          obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
          have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
            simpa [hsClk_owed, hsClk_start] using ho
          obtain ⟨t', dm', da', hclen, -, -⟩ :=
            choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left)
          obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
                { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            change Tcp.choose_len mem s now =
              ok (some (owedLen o),
                { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) at hclen
            simp only [hclen, bind_ok, uncurry, lw.as_ref, ho, hrq]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, s') := hprep
          rw [hprep'] at hprep0
          simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
          cases hprep0.1
      · -- emit strictly decreases owed_len
        intro s l h now hd s' out s'' out' ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _⟩ hprep hout hemit
        cases q with
        | nil =>
          have hlen0 : s.owed_len = 0#usize :=
            UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
          have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
          have hdef0 : s.deferred_mask = 0#u8 :=
            hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
          let at0 : Usize := if s.turn < n then s.turn else 0#usize
          have hat0 : 0 < n.val → at0.val < n.val := by
            intro hpos; simp only [at0]; split
            · rename_i hlt; exact hlt
            · simp; exact hpos
          obtain ⟨t', hloop, -⟩ := choose_len_loop1_closed hRows' n (TcpLayerStepClock.clockAt now) n.val s at0 0#usize
            (by simp) (by simpa using hat0) hcl
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare Tcp.choose_len
            simp only [TcpLayerStepClock.clock_at_eq, hnotpos, hdef0, decide_false, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
            have hcond : (if s.turn < n then ok s.turn else ok 0#usize) = ok at0 := by
              simp only [at0]; split <;> rfl
            rw [hcond, bind_ok, hloop, bind_ok]; simp [hdef0]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some hd, s') := hprep
          rw [hprep'] at hprep0
          simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
          cases hprep0.1
        | cons head rest =>
          have h0_raw := hqm.entry 0 (by simp)
          obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
          simp only [List.getElem_cons_zero] at hhead_eq
          subst hhead_eq
          let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
          have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
          have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
          have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
          have hpos : s.owed_len > 0#usize := by
            have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
          have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
            rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
          obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
          have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
            simpa [hsClk_owed, hsClk_start] using ho
          obtain ⟨t', dm', da', hclen, -, -⟩ :=
            choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left)
          obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
          let s1 : Tcp M Bf Rn Rw Ow :=
            { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
          have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
            rw [TcpLayerStepClock.step_clock_ite]
            by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
            · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
              simp [s1, sClk, hgt, hnot]
            · simp [s1, sClk, hgt]
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
                s1) := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
            simp only [hclen, bind_ok, uncurry, s1, lw.as_ref, ho, hrq]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some hd, s') := hprep
          rw [hprep'] at hprep0
          obtain ⟨hhd, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
          obtain rfl := Option.some.inj hhd
          have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
            { cap_eq := hqm_clk.cap_eq, cap_pos := hqm_clk.cap_pos, cap_add := hqm_clk.cap_add,
              start_lt := hqm_clk.start_lt, len_le := hqm_clk.len_le, q_len := hqm_clk.q_len,
              entry := hqm_clk.entry }
          obtain ⟨o', s2, htake, -, -, -, -, hqm2, -, -, -⟩ := take_owed_pop_spec lw hqm1
          have ho_eq : o' = o := by
            unfold Tcp.take_owed at htake
            dsimp only [s1] at htake
            rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
            obtain ⟨_, _, htake⟩ := bind_ok_inv htake
            obtain ⟨_, _, htake⟩ := bind_ok_inv htake
            simp only [lift, bind_ok] at htake
            split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
          subst o'
          have hout20 : out.length = (owedLen o).val := hout
          obtain ⟨out2, hwr, -, -, -⟩ := owed_write_spec o out hout20
          have hemit' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              mem s1 now out = ok ({ s2 with prepared := .Nothing }, out2) := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              Tcp.write_chosen Tcp.write_reset
            rw [hs1_sc, bind_ok]
            cases hts : o.ts_present <;>
              simp only [s1, htake, hts, Bool.false_eq_true, ↓reduceIte, fixed_len_add_12, owedLen,
                fictionet_proto_tcp.segment.Summary.absent, lift, bind_ok, uncurry, uncurry_apply_pair] at hwr ⊢ <;>
              (rw [hwr]; simp only [bind_ok, uncurry_apply_pair])
          have hemit0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              mem s1 now out = ok (s'', out') := hemit
          rw [hemit'] at hemit0
          obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hemit0)
          have hq1 := hqm.q_len
          have hq2 := hqm2.q_len
          simp only [List.length_cons] at hq1
          dsimp only
          omega
      · -- unsent strictly decreases owed_len
        intro s l h now hd s' f s'' ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _⟩ hprep hunsent
        cases q with
        | nil =>
          have hlen0 : s.owed_len = 0#usize :=
            UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
          have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
          have hdef0 : s.deferred_mask = 0#u8 :=
            hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
          let at0 : Usize := if s.turn < n then s.turn else 0#usize
          have hat0 : 0 < n.val → at0.val < n.val := by
            intro hpos; simp only [at0]; split
            · rename_i hlt; exact hlt
            · simp; exact hpos
          obtain ⟨t', hloop, -⟩ := choose_len_loop1_closed hRows' n (TcpLayerStepClock.clockAt now) n.val s at0 0#usize
            (by simp) (by simpa using hat0) hcl
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare Tcp.choose_len
            simp only [TcpLayerStepClock.clock_at_eq, hnotpos, hdef0, decide_false, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
            have hcond : (if s.turn < n then ok s.turn else ok 0#usize) = ok at0 := by
              simp only [at0]; split <;> rfl
            rw [hcond, bind_ok, hloop, bind_ok]; simp [hdef0]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some hd, s') := hprep
          rw [hprep'] at hprep0
          simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
          cases hprep0.1
        | cons head rest =>
          have h0_raw := hqm.entry 0 (by simp)
          obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
          simp only [List.getElem_cons_zero] at hhead_eq
          subst hhead_eq
          let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
          have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
          have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
          have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
          have hpos : s.owed_len > 0#usize := by
            have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
          have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
            rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
          obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
          have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
            simpa [hsClk_owed, hsClk_start] using ho
          obtain ⟨t', dm', da', hclen, -, -⟩ :=
            choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left)
          obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
          let s1 : Tcp M Bf Rn Rw Ow :=
            { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
          have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
                s1) := by
            unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
            simp only [hclen, bind_ok, uncurry, s1, lw.as_ref, ho, hrq]
          have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              mem s now = ok (some hd, s') := hprep
          rw [hprep'] at hprep0
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
          have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
            { cap_eq := hqm_clk.cap_eq, cap_pos := hqm_clk.cap_pos, cap_add := hqm_clk.cap_add,
              start_lt := hqm_clk.start_lt, len_le := hqm_clk.len_le, q_len := hqm_clk.q_len,
              entry := hqm_clk.entry }
          obtain ⟨o', s2, htake, -, -, -, -, hqm2, -, -, -⟩ := take_owed_pop_spec lw hqm1
          have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
            rw [TcpLayerStepClock.step_clock_ite]
            by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
            · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
              simp [s1, sClk, hgt, hnot]
            · simp [s1, sClk, hgt]
          have huns' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              mem s1 now f = ok { s2 with prepared := .Nothing } := by
            change Tcp.unsent_chosen mem s1 now = _
            unfold Tcp.unsent_chosen
            rw [hs1_sc, bind_ok]
            simp [s1, htake]
          have huns0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              mem s1 now f = ok s'' := hunsent
          rw [huns'] at huns0
          obtain rfl := ok_inj huns0
          have hq1 := hqm.q_len
          have hq2 := hqm2.q_len
          simp only [List.length_cons] at hq1
          dsimp only
          omega

#print axioms pads_nothing
#print axioms tcp_meets_rfc

end TcpLayerTop
