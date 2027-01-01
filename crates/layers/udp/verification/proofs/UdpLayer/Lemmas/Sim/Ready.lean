import UdpLayer.Lemmas.Sim.SendSource
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Top.LengthAllowed
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Clause.Proto

/-! # A send ready to go

`Ready` is the state `prepare = ok (some hd, s1)` leaves behind for `emit` or
`unsent`; `sendOf_source` and `sendOf_allowed` read the chosen send's source
and `rfc/udp`'s send rule for it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A queued send from 0.0.0.0 under the bootstrap permission, while its
port's binding holds it: valid as an initialization send. -/
structure SourceBoot (c : Cfg) (f : Udp.Host.SendFacts) (m : Meta) (req : Udp.Host.SendRequest) :
    Prop where
  /-- The entry carries the bootstrap mark. -/
  unspec : unspecOf m.entry = true
  /-- The configuration acquires the bootstrap permission. -/
  acquiring : c.boot = .Acquiring
  /-- The send facts read the permission. -/
  permitted : f.bootstrap = true
  /-- `rfc/udp` finds the source valid. -/
  source_ok : Udp.Host.SourceOk f (toAddress m.local) req.destination
  /-- It is an initialization send. -/
  init : Udp.Host.InitializationSend f (toAddress m.local) req.destination = true

/-- A queued send's source, one of the host's addresses, valid and not an
initialization send. -/
structure SourceChecked (c : Cfg) (f : Udp.Host.SendFacts) (m : Meta) (req : Udp.Host.SendRequest) :
    Prop where
  /-- The entry carries no bootstrap mark. -/
  specified : unspecOf m.entry = false
  /-- Its source resolves to itself. -/
  resolved : resolved m.local c.s4 c.s6 = ok m.local
  /-- `rfc/udp` finds the source valid. -/
  source_ok : Udp.Host.SourceOk f (toAddress m.local) req.destination
  /-- It is not an initialization send. -/
  not_init : Udp.Host.InitializationSend f (toAddress m.local) req.destination = false

/-- A queued send from 0.0.0.0 once its port's binding no longer holds the
bootstrap permission: refused `SourceNotLocal`. -/
structure SourceRefused (c : Cfg) (f : Udp.Host.SendFacts) (m : Meta) (req : Udp.Host.SendRequest) :
    Prop where
  /-- The entry carries the bootstrap mark. -/
  unspec : unspecOf m.entry = true
  /-- The configuration acquires the bootstrap permission. -/
  acquiring : c.boot = .Acquiring
  /-- The send facts do not grant the permission. -/
  not_permitted : f.bootstrap = false
  /-- `rfc/udp` refuses it `sourceNotLocal`. -/
  refusal : Udp.Host.RefusalAllowed f req .sourceNotLocal

/-- What `sendOf_source` says of a queued send's source, with the
pseudo-header addresses `A`. -/
structure SourceRead (c : Cfg) (f : Udp.Host.SendFacts) (m : Meta) (req : Udp.Host.SendRequest)
    (A : Udp.IpAddrs) : Prop where
  /-- The source and destination as the pseudo-header's addresses. -/
  same_ip : SameIp m.local m.remote A
  /-- How `rfc/udp` judges the source. -/
  verdict : SourceChecked c f m req ∨ SourceBoot c f m req ∨ SourceRefused c f m req

/-- A queued send's source as `rfc/udp` judges it, with `f`'s bootstrap
permission (`f.bootstrap`): one of the host's addresses, valid and not an
initialization send; or 0.0.0.0 under the permission while its port's
binding holds it, valid as an initialization send; or 0.0.0.0 once its
port's binding no longer holds it, refused `SourceNotLocal`. -/
theorem sendOf_source {c : Cfg} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {slot : Nat} {ended : Bool} (f : Udp.Host.SendFacts)
    (hhost : f.hostAddresses = hostAddressesOf c) (hsend : SendOf c pay m ⟨req, rep, slot, ended⟩) :
    ∃ A, SourceRead c f m req A := by
  obtain ⟨o, ho⟩ := hsend.outbound
  have hent := ho.entry
  have hdest := hsend.destination
  obtain hcs | ⟨hbs, hun⟩ : CheckedSource c m o.check ∨
      (BootSource c m req SourceCheck.Unspecified ∧ unspecOf m.entry = true) := by
    rcases ho.source with hcs | hbs | hrv
    · exact Or.inl hcs
    · exact Or.inr ⟨hbs.unspecified ▸ hbs, by rw [hent, hbs.unspecified]; rfl⟩
    · exact Or.inr ⟨hrv.boot, by rw [hent, hrv.revoked]; rfl⟩
  · have hsc := hcs.specified
    have hsr := hcs.not_revoked
    have hres := hcs.resolved
    have hsok := hcs.held
    obtain ⟨A, hsf⟩ := src_facts (hsok.imp id And.left) hres
    have hA := hsf.same_ip
    have hmem := hsf.host
    have hgrp := hsf.not_group
    have hzero := hsf.not_zero
    have hun : unspecOf m.entry = false := by
      rw [hent]; generalize o.check = sc at hsc hsr
      cases sc <;> first | rfl | exact absurd rfl hsc | exact absurd rfl hsr
    have hinit : Udp.Host.InitializationSend f (toAddress m.local) req.destination = false := by
      simp [Udp.Host.InitializationSend, hzero]
    exact ⟨A,
      { same_ip := hA
        verdict := Or.inl
          { specified := hun, resolved := hres,
            source_ok := Or.inl ⟨by rw [hhost]; exact hmem, hgrp, hzero⟩, not_init := hinit } }⟩
  · have hbso := bootSendOf_true hbs.boot_send
    have hlb := hbso.broadcast
    obtain ⟨A, hA⟩ := hbso.same_ip
    have hlb' : req.destination.limitedBroadcast = true := by rw [← hdest]; exact hlb
    cases hb : f.bootstrap
    · have hrf : Udp.Host.RefusalAllowed f req .sourceNotLocal := by
        refine ⟨toAddress m.local, hbs.asked, ?_⟩
        rintro (⟨-, -, hz'⟩ | hi)
        · rw [hbs.zero] at hz'; cases hz'
        · simp [Udp.Host.InitializationSend, hb] at hi
      exact ⟨A,
        { same_ip := hA
          verdict := Or.inr (Or.inr
            { unspec := hun, acquiring := hbs.acquiring, not_permitted := hb, refusal := hrf }) }⟩
    · have hi : Udp.Host.InitializationSend f (toAddress m.local) req.destination = true := by
        simp [Udp.Host.InitializationSend, hb, hbs.v4, hbs.zero, hlb']
      exact ⟨A,
        { same_ip := hA
          verdict := Or.inr (Or.inl
            { unspec := hun, acquiring := hbs.acquiring, permitted := hb, source_ok := Or.inr hi,
              init := hi }) }⟩

/-- A queued send fits. -/
theorem SendOf.sendFits {c : Cfg} {pay : List U8} {m : Meta} {t : Udp.Host.Taken} (send : SendOf c pay m t)
    (ports boots : List Udp.Host.ReceivePort) :
    Udp.Host.SendFits (sendFactsOf c ports boots t.req) t.req := by
  obtain ⟨_, out⟩ := send.outbound
  exact send.fits.sendFits (by rw [send.destination]) (by
      rw [← List.length_append, ← send.data, octs_length]; exact List.length_take_le _ _)
    (fun _ => send.options_fit) rfl (by rw [← out.src_port]; scalar_tac) (by rw [← send.dst_port]; scalar_tac) rfl

/-- The IP send of a queued send whose source `rfc/udp` finds valid, with the pseudo-header addresses `A` and the initialization
flag of the send (`InitializationSend`): allowed by `rfc/udp`. -/
theorem sendOf_allowed {c : Cfg} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {slot : Nat} {ended : Bool}
    (ports boots : List Udp.Host.ReceivePort) {A : Udp.IpAddrs}
    (hsend : SendOf c pay m ⟨req, rep, slot, ended⟩) (hA : SameIp m.local m.remote A)
    (hsok : Udp.Host.SourceOk (sendFactsOf c ports boots req) (toAddress m.local) req.destination) :
    Udp.Host.SendAllowed (sendFactsOf c ports boots req) req
      (.sent { ipv6 := !req.destination.isV4
               source := (toAddress m.local).octets
               destination := req.destination.octets
               protocol := Udp.protocolNumber.toNat
               tos := Udp.Host.sendTos req.tos
               hopLimit := req.ttl.map UInt8.toNat
               dfMode := req.dfMode
               initializing := Udp.Host.InitializationSend (sendFactsOf c ports boots req)
                 (toAddress m.local) req.destination
               options := Udp.Host.optionOctets req
               payload := Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
                 (Udp.transmittedChecksum (Udp.computedChecksum (Udp.sourceRouted A (Udp.Host.optionOctets req))
                   (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) } rep) := by
  have hdest := hsend.destination
  have hrep := hsend.reported
  have hssrc := hsend.source
  have hipA : Udp.Host.ipAddrs (toAddress m.local) req.destination = some A := hdest ▸ hA.ipAddrs
  have hchkAddrs : (Udp.Host.sendCtx (sendFactsOf c ports boots req) req A).checksumAddrs =
      Udp.sourceRouted A (Udp.Host.optionOctets req) := by
    cases A <;> rfl
  have hssrc' : Udp.Host.sendSource (sendFactsOf c ports boots req) req = some (toAddress m.local) :=
    hssrc
  have hsfits := hsend.sendFits ports boots
  have hdf := UdpClause.datagramFits_iff.mp (UdpClause.sendFits_iff.mp hsfits).datagram
  exact UdpClause.sent_allowed_iff.mpr ⟨toAddress m.local,
    { addressed := ⟨rfl, rfl, rfl⟩, protocol := rfl, options := rfl, hop_limit := rfl,
      tos := rfl, df_mode := rfl, initializing := rfl, receiver_limit := hsend.no_limit.symm,
      source := hssrc',
      reported_eq := (fun a ha => by dsimp only at hrep; rw [hrep, Option.some.injEq] at ha; exact ha.symm),
      source_ok := hsok, owns_port := rfl, fits := hsfits,
      encoded := ⟨A, hipA, UdpClause.encodes_iff.mpr ⟨_,
        { src_port := hdf.src_port, dst_port := hdf.dst_port, length := hdf.length, octets := rfl,
          checksum := Or.inl (by rw [hchkAddrs]) }⟩⟩ }⟩

variable {mem} in
/-- While a socket holding the bootstrap permission is bound to the port a
queued send is from (`BootsNow`), its send facts read the permission. -/
theorem bootstrap_of_bootsNow
    {c : Cfg}
    {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (hB : mem.BOOTSTRAP = ok .Acquiring)
    {m : Meta} {pay : List U8} {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {slot : Nat} {ended : Bool}
    (hbn : BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n m) (hsend : SendOf c pay m ⟨req, rep, slot, ended⟩)
    (ports : List Udp.Host.ReceivePort) :
    (sendFactsOf c ports q.host.bootstrap req).bootstrap = true := by
  obtain ⟨-, j, sj, hat⟩ := hbn
  have hp := hat.port_eq
  obtain ⟨o, ho⟩ := hsend.outbound
  have hcb : c.boot = .Acquiring := by
    have h := hs.boot.1.symm.trans hB
    rw [Result.ok.injEq] at h; exact h
  simp only [sendFactsOf, List.any_eq_true, beq_iff_eq]
  refine ⟨portOfSock sj, (hs.boot.ports _).2 ⟨j, sj, { lt := hat.below, row := hat.row, bound := (by rw [hp]; exact hat.port_ne), acquiring := hat.acquiring, boot := hcb }, rfl⟩, ?_⟩
  simp [portOfSock, hp, ho.entry, portOfEntry, ho.src_port]

/-- The datagram `m` goes from `source`: from its own, or, `initializing`, from
the unspecified address while the host acquires one and the socket bound to its
port holds the permission. -/
def GoesFrom (s : Udp X M P R AD) (n : Usize) (m : Meta) (source : fictionet_core.addresses.Address)
    (initializing : Bool) : Prop :=
  (initializing = false ∧ (∀ b, mem.BOOTSTRAP = ok b → (unspecOf m.entry && acquiringOf b) = false) ∧
    resolved m.local s.source4 s.source6 = ok source) ∨
  (initializing = true ∧ source = m.local ∧ bootOf m.entry = true ∧ mem.BOOTSTRAP = ok .Acquiring ∧
    BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n m)

/-- The state `prepare = ok (some hd, s1)` leaves behind for `emit` or `unsent`:
the chosen socket sends next the datagram that `hd` heads. -/
def Ready
    (s : Udp X M P R AD) (n : Usize) (hd : fictionet_core.layer.Header Rd) : Prop :=
  s.send_error = none ∧
  ∃ at' sock es met pay m addrR initializing,
    s.chosen = at' ∧ at'.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at' = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
    es[sock.waiting.val]? = some m ∧ LengthAllowed m.remote m.len ∧
    HEADER + m.len = ok hd.len ∧
    send_of addrR m.remote m.entry hd.len initializing = ok hd.requested ∧
    hd.least = 0#usize ∧ GoesFrom mem s n m addrR initializing

end UdpLayerSim
