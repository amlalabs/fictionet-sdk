import DnsWork.Names.Ends
import FictionetEngineDns.Groups.responder_store_CNAME
import FictionetEngineDns.Groups.responder_store_DNAME
import FictionetEngineDnsCounted.responder_store_Server_octets
import FictionetEngineDnsCounted.responder_store_Server_record
import FictionetEngineDnsCounted.responder_store_Server_zone

/-! # The names in the tables of a server

Every name that the tables hold ends within 255 octets, so what a walk over it costs does not depend on how much the server holds. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type _}

/-- The octets of a record that are copied into a reply: the name of the owner and the data. -/
def copied (row : responder.RecordRow) : Nat := row.owner_len.val + row.data_len.val

/-- The TYPE of a record that leads to another name. -/
def IsAlias (kind : U16) : Prop := kind = responder.store.CNAME ∨ kind = responder.store.DNAME

/-- The names of the tables end within 255 octets. -/
structure NamesEnd (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Prop where
  /-- The owner of a record. -/
  owner : ∀ i row c o c', i < s.records_len → (Counted.responder.store.Server.record MI s i).run = ok (row, c) →
    (Counted.responder.store.Server.octets MI s).run = ok (o, c') → Ends o row.owner.val 255
  /-- The name that a CNAME or a DNAME record leads to. It is all of the data. -/
  target : ∀ i row c, i < s.records_len → (Counted.responder.store.Server.record MI s i).run = ok (row, c) →
    IsAlias row.kind → row.data_len.val ≤ 255 ∧
      ∀ o c', (Counted.responder.store.Server.octets MI s).run = ok (o, c') → Ends o row.data.val 255
  /-- The origin of a zone. -/
  origin : ∀ i row c o c', i < s.zones_len → (Counted.responder.store.Server.zone MI s i).run = ok (row, c) →
    (Counted.responder.store.Server.octets MI s).run = ok (o, c') → Ends o row.origin.val 255
  /-- A blocked name. -/
  blocked : ∀ i rows row o c', i < s.blocked_len → MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst.as_ref s.arenas.blocked = ok rows →
    Slice.index_usize rows i = ok row → (Counted.responder.store.Server.octets MI s).run = ok (o, c') → Ends o row.name.val 255

end DnsWork
