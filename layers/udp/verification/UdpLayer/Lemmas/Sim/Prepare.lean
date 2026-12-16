import UdpLayer.Lemmas.Sim.Errored
import UdpLayer.Effect.Unsendable
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Inv.Sim.Frame
import RfcFormUdpCoherentView

/-! # Shared facts of the sending steps

The host's addresses are neither group nor zero addresses (`hostAddr*`),
`factsCoherent_of_cfg`, popping a send queue's front (`sim_tx_pop`), checking
one socket's sources keeps `Sim` (`sim_check_source`), and `RunSteps`, a chain
of factual `rfc/udp` steps. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))

theorem hostAddr4_not_group {s4 : U32} (h : group4 s4 = ok false) :
    (toAddress (.V4 (core.num.U32.to_be_bytes s4))).groupAddress = false := by
  obtain ⟨g, hg, hgv⟩ := group_spec (.V4 (core.num.U32.to_be_bytes s4))
  simp only [lift, bind_ok, from_to_u32] at hg
  rw [h, Result.ok.injEq] at hg
  rw [← hgv, ← hg]

theorem hostAddr6_not_group {s6 : U128} (h : group6 s6 = ok false) :
    (toAddress (.V6 (core.num.U128.to_be_bytes s6))).groupAddress = false := by
  obtain ⟨g, hg, hgv⟩ := group_spec (.V6 (core.num.U128.to_be_bytes s6))
  simp only [lift, bind_ok, from_to_u128] at hg
  rw [h, Result.ok.injEq] at hg
  rw [← hgv, ← hg]

private theorem eq_replicate_zero_of_all {l : List U8} (h : (octs l).all (· == 0) = true) :
    l = List.replicate l.length 0#u8 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hb : b = 0#u8 := UScalar.eq_of_val_eq (by
      have := congrArg UInt8.toNat h.1; simpa [UInt8.toNat] using this)
    rw [hb, List.length_cons, List.replicate_succ]
    exact congrArg (0#u8 :: ·) (ih h.2)

theorem hostAddr4_not_zero {s4 : U32} (h : s4 ≠ 0#u32) :
    (toAddress (.V4 (core.num.U32.to_be_bytes s4))).zero = false := by
  cases hz : (toAddress (.V4 (core.num.U32.to_be_bytes s4))).zero
  · rfl
  · exfalso; apply h
    have heq := eq_replicate_zero_of_all hz
    have harr : core.num.U32.to_be_bytes s4 = Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8] := by
      apply Std.Array.ext
      rw [heq]; simp
    have h0 := congrArg core.num.U32.from_be_bytes harr
    rw [from_to_u32] at h0
    rw [h0]
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide

theorem hostAddr6_not_zero {s6 : U128} (h : s6 ≠ 0#u128) :
    (toAddress (.V6 (core.num.U128.to_be_bytes s6))).zero = false := by
  cases hz : (toAddress (.V6 (core.num.U128.to_be_bytes s6))).zero
  · rfl
  · exfalso; apply h
    have heq := eq_replicate_zero_of_all hz
    have harr : core.num.U128.to_be_bytes s6 = Std.Array.make 16#usize (List.replicate 16 0#u8) := by
      apply Std.Array.ext
      rw [heq]; simp
    have h0 := congrArg core.num.U128.from_be_bytes harr
    rw [from_to_u128] at h0
    rw [h0]
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u128_from_be_bytes]
    decide

/-- An address that is not zero and not a group address, read as `rfc/udp`'s. -/
theorem unicast_valid {a : fictionet_core.addresses.Address} (h : Unicast a) :
    (toAddress a).groupAddress = false ∧ (toAddress a).zero = false := by
  cases a with
  | V4 o =>
    have hg := hostAddr4_not_group (s4 := core.num.U32.from_be_bytes o) (by rw [UdpEffect.group4_eq, h.2])
    have hz := hostAddr4_not_zero h.1
    rw [to_from_u32] at hg hz; exact ⟨hg, hz⟩
  | V6 o =>
    have hg := hostAddr6_not_group (s6 := core.num.U128.from_be_bytes o) (by rw [UdpEffect.group6_eq, h.2])
    have hz := hostAddr6_not_zero h.1
    rw [to_from_u128] at hg hz; exact ⟨hg, hz⟩

/-- The configuration's `Udp.Host.Facts` are coherent (`Facts.Coherent`)
whenever `CfgOk c`, `facts.ephemeral.Permitted`, and every environment draw
is valid for `facts.ephemeral`. -/
theorem factsCoherent_of_cfg {c : Cfg} (hcfg : CfgOk c) (facts : Udp.Host.Facts)
    (hset : facts.settings = { receiveBuffer := some c.cap })
    (hsbuf : facts.sendBuffer = some c.cap)
    (hmopt : facts.maxSendOptions = some 0)
    (hhosts : facts.hostAddresses = hostAddressesOf c)
    (htp : facts.sendTunnelPorts = Udp.noTunnelPorts)
    (hfrag : facts.localFragmentation = false)
    (hsend : facts.sendFacts = sendFactsOf c)
    (hview : facts.host = hostViewOf c)
    (hef : facts.ephemeral.Permitted)
    (hdraw : ∀ k ports req, (facts.ephemeralDraw k ports req).Valid facts.ephemeral) :
    facts.Coherent := by
  have hvalid : ∀ a ∈ hostAddressesOf c, a.groupAddress = false ∧ a.zero = false := by
    have hlisted : ∀ a ∈ listedAddressesOf c, a.groupAddress = false ∧ a.zero = false := by
      simp only [listedAddressesOf, List.forall_mem_append]
      refine ⟨⟨⟨fun a ha => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩, fun a ha => ?_⟩
      · by_cases hc4 : c.s4 = 0#u32
        · simp [hc4] at ha
        · simp only [hc4, ↓reduceIte, List.mem_singleton] at ha
          subst ha
          exact ⟨hostAddr4_not_group (hcfg.s4_not_group hc4), hostAddr4_not_zero hc4⟩
      · by_cases hc6 : c.s6 = 0#u128
        · simp [hc6] at ha
        · simp only [hc6, ↓reduceIte, List.mem_singleton] at ha
          subst ha
          exact ⟨hostAddr6_not_group (hcfg.s6_not_group hc6), hostAddr6_not_zero hc6⟩
      · simp only [List.mem_map, List.mem_filter, bne_iff_ne] at ha
        obtain ⟨x, ⟨hx, hx0⟩, rfl⟩ := ha
        exact ⟨hostAddr4_not_group (hcfg.addrs4 x hx).1, hostAddr4_not_zero hx0⟩
      · simp only [List.mem_map, List.mem_filter, bne_iff_ne] at ha
        obtain ⟨x, ⟨hx, hx0⟩, rfl⟩ := ha
        exact ⟨hostAddr6_not_group (hcfg.addrs6_not_group x hx), hostAddr6_not_zero hx0⟩
    intro a ha
    cases hon : c.addrs.any_ip
    · rw [hostAddressesOf_any_ip_off hon] at ha
      exact hlisted a ha
    · simp only [hostAddressesOf, hon, List.mem_append, List.mem_map] at ha
      rcases ha with ha | ⟨x, hx, rfl⟩
      · exact hlisted a ha
      · exact unicast_valid ((mem_everyUnicast x).1 hx)
  refine (Udp.Host.coherent_iff facts).2
    { host_addresses := by rw [hview, hhosts]; rfl
      receive_buffer := by
        rw [hset]; intro cap hc; simp only [Option.some.injEq] at hc; subst hc; exact hcfg.min_receive_buffer
      send_buffer := by
        rw [hsbuf]; intro cap hc; simp only [Option.some.injEq] at hc; subst hc; exact hcfg.min_receive_buffer
      unicast := by rw [hhosts]; exact hvalid
      source_sound := ⟨by rw [hview]; exact hvalid, ?_⟩
      ephemeral := hef
      draw_valid := hdraw
      send := fun ports boots req => ?_ }
  · intro remote tos a hget
    rw [hview] at hget
    simp only [hostViewOf] at hget
    cases remote with
    | v4 d hd =>
      simp only [Udp.Host.Address.isV4, ↓reduceIte] at hget
      by_cases hc4 : c.s4 = 0#u32
      · simp [hc4] at hget
      · simp only [hc4, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact ⟨by rw [hview]; exact listed_mem_hostAddressesOf (by simp [listedAddressesOf, hc4]),
          by simp [Udp.Host.Address.sameFamily, toAddress, Udp.Host.Address.isV4]⟩
    | v6 d hd =>
      simp only [Udp.Host.Address.isV4, Bool.false_eq_true, ↓reduceIte] at hget
      by_cases hc6 : c.s6 = 0#u128
      · simp [hc6] at hget
      · simp only [hc6, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact ⟨by rw [hview]; exact listed_mem_hostAddressesOf (by simp [listedAddressesOf, hc6]),
          by simp [Udp.Host.Address.sameFamily, toAddress, Udp.Host.Address.isV4]⟩
  · cases facts
    dsimp only at hsend hhosts htp hfrag hview hsbuf hmopt
    subst hsend hhosts htp hfrag hview hsbuf hmopt
    exact
      { host_addresses := rfl, tunnel_ports := rfl, local_fragmentation := rfl, send_buffer := rfl,
        max_options := rfl, owns_source_port := fun _ => rfl, bootstrap := rfl,
        no_route := fun _ => Or.inl rfl, chosen_source := rfl
        mms_s := fun _ _ => by simp only [sendFactsOf, hostViewOf]; cases req.destination.isV4 <;> rfl }

/-- Move the head of one row's queue in front of the concatenated queues. -/
theorem perm_flatMap_head {α : Type} (g : Nat → List α) (n k : Nat)
    (x : α) (rest : List α) (inside : k < n) (head : g k = x :: rest) :
    ((List.range n).flatMap g).Perm
      (x :: (List.range n).flatMap fun i => if i = k then rest else g i) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton]
    by_cases e : k = m
    · subst e
      have hpre : (List.range k).flatMap (fun i => if i = k then rest else g i) =
          (List.range k).flatMap g := by
        apply List.flatMap_congr
        intro i hi
        rw [List.mem_range] at hi
        simp [show i ≠ k by omega]
      rw [hpre, head]
      simp only [↓reduceIte]
      exact List.perm_middle
    · have hlt : k < m := by omega
      have hne : m ≠ k := fun h => e h.symm
      simp only [hne, ↓reduceIte]
      exact ((ih hlt).append_right (g m)).trans (by simp only [List.cons_append]; exact .refl _)

/-- Removing the head of row `k`'s list from `(List.range n).flatMap g`
matches removing that element from any permutation `L`. -/
theorem perm_flatMap_tail {α : Type} (g : Nat → List α) (n k : Nat) (x : α) (rest L : List α)
    (hk : k < n) (hgk : g k = x :: rest) (hperm : ((List.range n).flatMap g).Perm L) :
    ∃ pre post, L = pre ++ x :: post ∧
      ((List.range n).flatMap (fun i => if i = k then rest else g i)).Perm (pre ++ post) := by
  have h1 : L.Perm (x :: (List.range n).flatMap (fun i => if i = k then rest else g i)) :=
    hperm.symm.trans (perm_flatMap_head g n k x rest hk hgk)
  obtain ⟨pre, post, hL⟩ := List.append_of_mem (h1.mem_iff.2 List.mem_cons_self)
  refine ⟨pre, post, hL, ?_⟩
  have h2 : (x :: (List.range n).flatMap (fun i => if i = k then rest else g i)).Perm
      (x :: (pre ++ post)) := by
    rw [hL] at h1
    exact h1.symm.trans List.perm_middle
  exact (List.perm_cons x).1 h2

/-- A row's place is not `UNFIT`, the mark of a datagram `set_sizes` dropped. -/
theorem ne_unfit {at' n : Usize} (h : at'.val < n.val) : at' ≠ UNFIT := by
  intro e
  rw [e] at h
  have hn := n.hBounds
  simp only [UNFIT, core.num.Usize.MAX] at h
  scalar_tac

/-- A datagram `fits_family` refuses fits no `rfc/udp` send. -/
theorem not_fits_rfc (r : fictionet_core.addresses.Address) (len s4 s6 : Usize)
    (hf : fits_family r len s4 s6 ≠ ok true) :
    ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
      req.destination.isV4 = (match (generalizing := false) r with | .V4 _ => true | .V6 _ => false) →
      req.data.length = len.val → req.options = [] → req.srcPort < 65536 →
      req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
      f.mmsS = (match (generalizing := false) r with | .V4 _ => s4.val | .V6 _ => s6.val) →
      ¬ Udp.Host.SendFits f req := by
  intro f req h1 h2 h3 h4 h5 h6 hroute h7 hfits
  obtain ⟨b3, hb3, hb3v⟩ : ∃ b3, fits_family r len s4 s6 = ok b3 ∧
      (b3 = true ↔ Udp.Host.SendFits f req) := by
    revert h1 h7
    rcases r with a | a <;> intro h1 h7
    · exact UdpLayerSend.fits_family_rfc (.V4 a) len s4 s6 f req h1 h2 h3 hroute h4 h5 h6 h7
    · exact UdpLayerSend.fits_family_rfc (.V6 a) len s4 s6 f req h1 h2 h3 hroute h4 h5 h6 h7
  exact hf (by rw [hb3, hb3v.2 hfits])

/-- The send taken off a send queue: the send `req` with its reported source
`rep` and whether its bootstrap permission ended, and the sends before
(`pre`) and after (`post`) it among those taken. -/
structure TxPop where
  /-- The send. -/
  req : Udp.Host.SendRequest
  /-- Its reported source. -/
  rep : Option Udp.Host.Address
  /-- Its bootstrap permission ended. -/
  ended : Bool
  /-- The sends taken before it. -/
  pre : List Udp.Host.Taken
  /-- The sends taken after it. -/
  post : List Udp.Host.Taken

/-- The queued entry `m`, its run in `pay`, stands for the send `o.req` taken
between `o.pre` and `o.post`, and the state `s'` stands for the reading `q'`
with that send gone from the sends taken. -/
structure TxPopOut (c : Cfg) (pay : Slice U8) (m : Meta) (q : Udp.Host.Run) (s' : Udp X M P R AD)
    (q' : Udp.Host.Run) (ups : List Up') (n : Usize) (o : TxPop) : Prop where
  /-- The entry stands for the send. -/
  send : SendOf c pay.val m ⟨o.req, o.rep, o.ended⟩
  /-- Where the send is among those taken. -/
  split : q.sending = o.pre ++ ⟨o.req, o.rep, o.ended⟩ :: o.post
  /-- The state after stands for the reading without it. -/
  sim : Sim mem c s' { q' with sending := o.pre ++ o.post } ups n

/-- The FIFO witness of the ordinary UDP simulation. An annotated call
history can supply this witness explicitly before a queue pop. -/
abbrev RowsWithSends (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run)
    (ups : List Up') (n : Usize) (g : Nat → List Udp.Host.Taken) : Prop :=
  (∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i sock (g i.val)) ∧
  (∀ i, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none →
    g i.val = [] ∧ handlePort ups i = nullPort) ∧
  ((List.range n.val).flatMap g).Perm q.sending

/-- Native readback identifying a consumed queue head and the row left by
that operation. The abstract split may select an equal occurrence elsewhere
in the unannotated list. -/
def ConsumedSend (c : Cfg) (s next : Udp X M P R AD) (q after : Udp.Host.Run)
    (history : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken)
    (request : Udp.Host.SendRequest) (source : Option Udp.Host.Address) (ended : Bool)
    (waitAfter : WaitV6 → WaitV6) : Prop :=
  ∃ i old new remaining earlier later, i.val < n.val ∧
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
    (∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j =
      if j = i then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j) ∧
    new.wait_v6 = waitAfter old.wait_v6 ∧
    g i.val = ⟨request, source, ended⟩ :: remaining ∧
    q.sending = earlier ++ ⟨request, source, ended⟩ :: later ∧
    after.sending = earlier ++ later ∧
    RowsWithSends mem c next after history n (fun j => if j = i.val then remaining else g j)

/-- Popping the oldest send from socket `at'` preserves `Sim` and removes its
`(req, rep)` entry from `q.sending`. -/
theorem sim_tx_pop_from_rows
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    {at' : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8} {q' : Queue M P}
    (hatn : at'.val < n.val) (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at' = ok (some sock))
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at' = ok (some sock, back))
    (hv : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (hv' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q' rest met pay)
    (turn' chosen' : Usize) (se' : Option Nr) (sea' : Usize)
    (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (herrs' : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (hbound' : errs'.length ≤ sent') (hsea' : se' = none ∨ sea' ≠ UNFIT)
    (wait_v6' : WaitV6 := .None) :
    ∃ (o : TxPop) (remaining : List Udp.Host.Taken),
      let next : Udp X M P R AD :=
        { s with rows := back (some { sock with tx := q', wait_v6 := wait_v6' })
                 turn := turn', chosen := chosen', send_error := se', send_error_at := sea' }
      let updated : Udp.Host.Run := { q with host := { q.host with sent := sent' }, errors := errs' }
      g at'.val = ⟨o.req, o.rep, o.ended⟩ :: remaining ∧
      TxPopOut mem c pay m q next updated ups n o ∧
      RowsWithSends mem c next { updated with sending := o.pre ++ o.post } ups n
        (fun i => if i = at'.val then remaining else g i) := by
  obtain ⟨hg, hgn, hperm⟩ := rowView
  have hr0 := hg at' sock hatn hrow
  obtain ⟨es0, met0, pay0, htq0⟩ := hr0.tx
  have hv0 := htq0.view
  have hcap0 := htq0.cap
  have hfa0 := htq0.sends
  obtain ⟨hes, hmet, hpay⟩ := view_det hv0 hv
  rcases hes with rfl; rcases hmet with rfl; rcases hpay with rfl
  generalize hgk : g at'.val = g0 at hfa0
  cases hfa0 with
  | cons hsend hrest =>
    rename_i p grest
    rcases p with ⟨req, rep, ended⟩
    obtain ⟨pre, post, hsplit, hperm'⟩ :=
      perm_flatMap_tail g n.val at'.val ⟨req, rep, ended⟩ grest q.sending hatn hgk hperm
    set sock1 : Socket M P := { sock with tx := q', wait_v6 := wait_v6' } with hsock1
    have hwrit := hRows.law.write s.rows at' sock back hrm sock1
    have hcnt := hwrit.count
    have hrow' := hwrit.rows
    let next : Udp X M P R AD :=
      { s with rows := back (some sock1), turn := turn', chosen := chosen', send_error := se'
               send_error_at := sea' }
    let updated : Udp.Host.Run :=
      { q with host := { q.host with sent := sent' }, errors := errs', sending := pre ++ post }
    have nextRows : RowsWithSends mem c next updated ups n (fun i => if i = at'.val then grest else g i) := by
      refine ⟨fun i si hi hsi => ?_,
        fun i hi hsi => ?_, hperm'⟩
      · rw [hrow'] at hsi
        by_cases e : i = at'
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          simp only [↓reduceIte]
          exact { handle := hr0.handle, rx := RxQueue.socket hr0.rx rfl rfl rfl rfl, tx := ⟨rest, met0, pay0, { view := hv', cap := hcap0, sends := hrest }⟩ }
        · have hev : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e] at hsi
          simp only [hev, ↓reduceIte]
          exact row_congr (hg i si hi hsi) rfl rfl
      · rw [hrow'] at hsi
        by_cases e : i = at'
        · rw [ite_eq_left e] at hsi; simp at hsi
        · have hev : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e] at hsi
          simp only [hev, ↓reduceIte]
          exact hgn i hi hsi
    refine ⟨{ req := req, rep := rep, ended := ended, pre := pre, post := post }, grest, rfl,
      ⟨hsend, hsplit, ?_⟩, nextRows⟩
    refine sim_frame hs [.rows, .turn, .chosen, .sendError, .sendErrorAt] [.sent, .sending, .errors] (by sim_same) (by sim_kept) ?_
    sim_rest
    case config => exact { hs.config with send_error := hsea' }
    case count => exact by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.count (back (some sock1)) = ok n; rw [hcnt, hs.count]
    case slots => exact by show Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some sock1)) = c.slotCount
                           rw [udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hrow hrm, hs.slots]
    case ports =>
      intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, si, hb_i, rfl⟩
        have hi := hb_i.lt
        have hsi := hb_i.row
        have hpi := hb_i.bound
        by_cases e : i = at'
        · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, sock1, { lt := hatn, row := (by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock1)) i = _; rw [hrow']; simp), bound := hpi }, rfl⟩
        · exact ⟨i, si, { lt := hi, row := (by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock1)) i = _; rw [hrow', ite_eq_right e]; exact hsi), bound := hpi }, rfl⟩
      · rintro ⟨i, si, hb_i, rfl⟩
        have hi := hb_i.lt
        have hsi := hb_i.row
        have hpi := hb_i.bound
        rw [hrow'] at hsi
        by_cases e : i = at'
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, sock, { lt := hatn, row := hrow, bound := hpi }, rfl⟩
        · rw [ite_eq_right e] at hsi; exact ⟨i, si, { lt := hi, row := hsi, bound := hpi }, rfl⟩
    case apart =>
      intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
      dsimp only at hs1 hs2
      rw [hrow'] at hs1 hs2
      by_cases e1 : i1 = at'
      · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
        rw [ite_eq_right (Ne.symm hne)] at hs2
        exact hs.apart i1 i2 sock s2 hi1 hi2 hrow hs2 hp1 hp2 hne
      · rw [ite_eq_right e1] at hs1
        by_cases e2 : i2 = at'
        · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
          exact hs.apart i1 i2 s1 sock hi1 hi2 hs1 hrow hp1 hp2 hne
        · rw [ite_eq_right e2] at hs2
          exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
    case errs => exact herrs'
    case sentBound => exact hbound'
    case rows =>
      exact ⟨fun i => if i = at'.val then grest else g i, nextRows⟩
    case boot => exact boot_replace hs.boot rfl at' sock sock1 hrow hrow' rfl rfl rfl rfl

/-- Popping the oldest send from socket `at'` preserves `Sim` and removes its
`(req, rep)` entry from `q.sending`. -/
theorem sim_tx_pop
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n)
    {at' : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8} {q' : Queue M P}
    (hatn : at'.val < n.val) (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at' = ok (some sock))
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at' = ok (some sock, back))
    (hv : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (hv' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q' rest met pay)
    (turn' chosen' : Usize) (se' : Option Nr) (sea' : Usize)
    (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (herrs' : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (hbound' : errs'.length ≤ sent') (hsea' : se' = none ∨ sea' ≠ UNFIT)
    (wait_v6' : WaitV6 := .None) :
    ∃ o : TxPop, TxPopOut mem c pay m q
      ({ s with rows := back (some { sock with tx := q', wait_v6 := wait_v6' }), turn := turn', chosen := chosen', send_error := se', send_error_at := sea' } : Udp X M P R AD)
      { q with host := { q.host with sent := sent' }, errors := errs' } ups n o := by
  obtain ⟨g, rowView⟩ := hs.rows
  obtain ⟨popped, _, _, read, _⟩ := sim_tx_pop_from_rows mem hRows hs (g := g) rowView
    hatn hrow hrm hv hv' turn' chosen' se' sea' sent' errs' herrs' hbound' hsea' wait_v6'
  exact ⟨popped, read⟩

/-- A chain of factual `rfc/udp` steps from `q` to `q'`. -/
inductive RunSteps (facts : Udp.Host.Facts) :
    Udp.Host.Run → List (Udp.Host.Ev Msg) → Udp.Host.Run → Prop
  | nil {q : Udp.Host.Run} : RunSteps facts q [] q
  | cons {q q1 q2 : Udp.Host.Run} {e : Udp.Host.Ev Msg} {es : List (Udp.Host.Ev Msg)} :
      e.Factual facts q → Udp.Host.RunStep q e q1 → RunSteps facts q1 es q2 →
      RunSteps facts q (e :: es) q2

/-- Checking the sources of one socket (`Socket::check_source`) keeps `Sim`:
the socket stands for the same receive port and the same sends. -/
theorem sim_check_source_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    {at' : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    (hatn : at'.val < n.val) (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at' = ok (some sock))
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at' = ok (some sock, back)) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock c.s4 c.s6 s.addresses = ok sock' ∧
      Sim mem c ({ s with rows := back (some sock') } : Udp X M P R AD) q ups n ∧
      sock'.wait_v6 = sock.wait_v6 ∧
      RowsWithSends mem c { s with rows := back (some sock') } q ups n g := by
  obtain ⟨hg, hgn, hperm⟩ := rowView
  have hr0 := hg at' sock hatn hrow
  obtain ⟨sock', hck, hcs⟩ :=
    check_source_row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM sock hr0.tx mem.AddressListInst s.addresses hs.config.addresses c.s4 c.s6 rfl rfl
  have hp := hcs.port
  have ha := hcs.address
  have hr := hcs.remote
  have hrx := hcs.rx
  have hb := hcs.bootstrap
  have htx := hcs.tx
  have hwrit := hRows.law.write s.rows at' sock back hrm sock'
  have hcnt := hwrit.count
  have hrows := hwrit.rows
  have hpo : portOfSock sock' = portOfSock sock := by simp [portOfSock, hp, ha, hr]
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) j =
      if j = at' then ok (some sock') else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j := hrows
  have conv : ∀ k sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) k = ok (some sk) →
      ∃ sk0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows k = ok (some sk0) ∧ portOfSock sk = portOfSock sk0 ∧
        sk.port = sk0.port := by
    intro k sk h
    rw [hrow'] at h
    by_cases e : k = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨sock, hrow, hpo, hp⟩
    · rw [ite_eq_right e] at h; exact ⟨sk, h, rfl, rfl⟩
  have nextRows : RowsWithSends mem c { s with rows := back (some sock') } q ups n g := by
    refine ⟨(fun j sj hj hsj => ?_), (fun j hj hsj => ?_), hperm⟩
    · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) j = ok (some sj) at hsj
      rw [hrow'] at hsj
      by_cases e : j = at'
      · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
        obtain ⟨es, met, pay, hrq⟩ := hr0.rx
        have hv := hrq.view
        have hcap := hrq.cap
        have hdg := hrq.datagrams
        have h0 := hrq.unbound
        have hheld := hrq.held
        have hent : heldOfEntry sock' pay.val = heldOfEntry sock pay.val := by
          funext m; simp [heldOfEntry, hpo, hp]
        refine { handle := by rw [hr0.handle, hp, hpo], rx := ⟨es, met, pay, { view := (by rw [hrx]; exact hv), cap := hcap, datagrams := hdg, unbound := (fun e => h0 (by rw [← hp]; exact e)), held := (fun e => ?_) }⟩, tx := htx }
        rw [hent, hpo]
        exact hheld (by rw [← hp]; exact e)
      · rw [ite_eq_right e] at hsj
        exact row_congr (hg j sj hj hsj) rfl rfl
    · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) j = ok none at hsj
      rw [hrow'] at hsj
      by_cases e : j = at'
      · subst e; simp at hsj
      · rw [ite_eq_right e] at hsj; exact hgn j hj hsj
  refine ⟨sock', hck, ?_, hcs.wait_v6, nextRows⟩
  refine sim_frame hs [.rows] [] (by sim_same) (by sim_kept) ?_
  sim_rest
  case count => exact by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.count (back (some sock')) = ok n; rw [hcnt, hs.count]
  case slots => exact by show Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some sock')) = c.slotCount
                         rw [udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hrow hrm, hs.slots]
  case' ports => refine fun p => ?_
  · rw [hs.ports p]
    constructor
    · rintro ⟨i, si, hb_i, rfl⟩
      have hi := hb_i.lt
      have hsi := hb_i.row
      have hpi := hb_i.bound
      by_cases e : i = at'
      · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        exact ⟨i, sock', { lt := hi, row := by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) i = _; rw [hrow']; simp, bound := by rw [hp]; exact hpi }, hpo.symm⟩
      · exact ⟨i, si, { lt := hi, row := by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) i = _; rw [hrow', ite_eq_right e]; exact hsi, bound := hpi }, rfl⟩
    · rintro ⟨i, si, hb_i, rfl⟩
      have hi := hb_i.lt
      have hsi := hb_i.row
      have hpi := hb_i.bound
      obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
      exact ⟨i, si0, { lt := hi, row := hsi0, bound := by rw [← hpi']; exact hpi }, hpoi⟩
  case' apart => refine fun i j si sj hi hj hsi hsj hpi hpj hij => ?_
  · show ¬ (portOfSock si).Overlaps (portOfSock sj)
    obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
    obtain ⟨sj0, hsj0, hpoj, hpj'⟩ := conv j sj hsj
    rw [hpoi, hpoj]
    exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 (by rw [← hpi']; exact hpi) (by rw [← hpj']; exact hpj) hij
  case rows => exact Exists.intro g nextRows
  case boot => exact boot_replace hs.boot rfl at' sock sock' hrow hrows hp hb ha hr

theorem sim_check_source
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    {at' : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    (hatn : at'.val < n.val) (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at' = ok (some sock))
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at' = ok (some sock, back)) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock c.s4 c.s6 s.addresses = ok sock' ∧
      Sim mem c ({ s with rows := back (some sock') } : Udp X M P R AD) q ups n := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨checked, run, sim, _, _⟩ :=
    sim_check_source_from_rows mem hM hRows hs (g := g) view hatn hrow hrm
  exact ⟨checked, run, sim⟩

/-- `awaits_source` answers `false` for a datagram that does not fit. -/
theorem awaits_source_false
    (self : Udp X M P R AD) (m : Meta)
    (hf : fits_family m.remote m.len self.size4_max self.size6_max = ok false) :
    Udp.awaits_source mem self m = ok false := by
  unfold Udp.awaits_source
  rcases hl : m.local with u | u <;> rcases hr : m.remote with y | y <;> rw [hr] at hf <;>
    simp [lift, hf]

/-- `held_source` answers `false` for a datagram that does not fit. -/
theorem held_source_false_of_unfit
    (self : Udp X M P R AD) (m : Meta) (a : UdpEffect.AddressLists)
    (hA : UdpEffect.ReadsAs mem.AddressListInst self.addresses a)
    (hf : fits_family m.remote m.len self.size4_max self.size6_max = ok false) :
    Udp.held_source mem self m = ok false := by
  obtain ⟨b, hb⟩ := UdpQueue.same_family_total m.local m.remote
  have hsc := UdpEffect.check_eq hA self.source4 self.source6 m.local
  unfold Udp.held_source
  simp only [hb, hsc, hf, bind_ok]
  cases UdpEffect.checkOf self.source4 self.source6 a m.local <;> simp

theorem runs_of_runSteps {facts : Udp.Host.Facts} {l es : List (Udp.Host.Ev Msg)}
    {q q' : Udp.Host.Run}
    (hr : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (hs : RunSteps facts q es q') :
    Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') (l ++ es) q' := by
  induction hs generalizing l with
  | nil => simpa using hr
  | @cons _ _ _ e es hf hstep _ ih =>
    rw [show l ++ (e :: es) = (l ++ [e]) ++ es by simp]
    exact ih (Rfc.Runs.snoc hr ⟨hf, hstep⟩)

variable {refM} {refP} in
/-- Changing only `Socket.deferred` preserves `Row`. -/
theorem row_deferred_congr
    {c : Cfg} {q : Udp.Host.Run} {ups : List Up'}
    {i : Usize} {s : Socket M P} {g : List Udp.Host.Taken}
    (hr : Row refM refP c q ups i s g) (d : Bool) :
    Row refM refP c q ups i { s with deferred := d } g :=
  ⟨hr.handle, RxQueue.socket hr.rx rfl rfl rfl rfl, hr.tx⟩

/-- Refilling the report slot removes the failed socket's head send and owes one
error to the application. -/
theorem queue_failed_resolution_sim {c : Cfg} {s s' : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    s' = s ∨ ∃ popped : TxPop,
      q.sending = popped.pre ++ ⟨popped.req, popped.rep, popped.ended⟩ :: popped.post ∧
      Sim mem c s'
        { q with host := { q.host with sent := q.host.sent + 1 }
                 sending := popped.pre ++ popped.post
                 errors := [.addressUnreachable6] } ups n ∧
      ∃ i sock, s'.send_error_at = i ∧ i.val < n.val ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) ∧
        sock.wait_v6 = .Failed ∧ sock.tx.len ≠ 0#usize := by
  cases queue_failed_resolution_effect mem s s' n sim.count run with
  | unchanged => exact Or.inl rfl
  | @queued at_ sock popped within read failed nonempty drop =>
    obtain ⟨queues, socket, _, _⟩ := sim.rows
    obtain ⟨entries, met, pay, tx⟩ := (socket at_ sock within read).tx
    cases entries with
    | nil =>
      have empty : sock.tx.len = 0#usize := by
        apply UScalar.eq_of_val_eq
        simpa using tx.view.len
      exact False.elim (nonempty empty)
    | cons head rest =>
      obtain ⟨row, back, access⟩ := rows.law.agree s.rows at_
      have rowEq := Library.ok_inj (access.row.symm.trans read)
      subst row
      obtain ⟨newQueue, pop, tail⟩ := pop_view
        mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
      have refused := refuse_spec mem s at_ sock back access.row_mut newQueue pop
      have poppedEq := Library.ok_inj (drop.symm.trans refused)
      subst popped
      obtain ⟨removed, result⟩ := sim_tx_pop mem rows sim within read access.row_mut tx.view tail
        s.turn s.chosen (some .AddressUnreachable6) at_ (q.host.sent + 1)
        [.addressUnreachable6] rfl (by simp) (Or.inr (ne_unfit within))
      exact Or.inr ⟨removed, result.split, result.sim, at_, sock, rfl, within, read, failed, nonempty⟩


end UdpLayerSim
