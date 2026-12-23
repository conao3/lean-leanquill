import Audit.Generators

open Leanquill LeanquillAudit

set_option assay.failOnHole true

#assay validIdent using validIdent_iff
#assay quoteIdent using unquoteIdent_quoteIdent quoteIdent_injective
#assay assignSlots using assignSlots_slots_numbered assignSlots_params
#assay renderPiecesWith using lexPiecesWith_renderPiecesWith
