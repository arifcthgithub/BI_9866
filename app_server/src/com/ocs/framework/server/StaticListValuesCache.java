/*
 * ===============================================================================
 *
 * ModusLink Open Channel Solutions Software License.
 *
 * Copyright (c) 2000 - 2009 ModusLink Open Channel Solutions, Inc.
 * All rights reserved.
 *
 * This file contains proprietary information of ModusLink Open Channel Solutions.
 * Copying or reproduction without prior written approval is prohibited.
 * 
 *
 * ===============================================================================
 */

package com.ocs.framework.server;

import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.OutputStreamWriter;
import java.math.BigDecimal;
import java.net.Inet4Address;
import java.net.InetAddress;
import java.sql.BatchUpdateException;
import java.sql.PreparedStatement;
import java.sql.SQLException;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.ListIterator;
import java.util.Map;
import java.util.Properties;
import java.util.Set;

import com.ocs.framework.cache.CustomPropertyCacheLoaderImpl;
import com.ocs.framework.cache.PoeticCacheConstants;
import com.ocs.framework.cache.PoeticCacheManager;
import com.ocs.framework.messaging.FrameworkRequest;
import com.ocs.framework.messaging.Message;
import com.ocs.framework.messaging.PoeticResponse;
import com.ocs.framework.transactpersist.IDataAccess;
import com.ocs.framework.transactpersist.IResultSet;
import com.ocs.framework.transactpersist.SelectStatement;
import com.ocs.framework.transactpersist.adapter.IDBAdapter;
import com.ocs.framework.transactpersist.sql.CriteriaSet;
import com.ocs.framework.transactpersist.sql.SelectStatementBuilder;
import com.ocs.framework.transactpersist.sql.StatementBuilder;
import com.ocs.framework.transactpersist.sql.sqlConstants;
import com.ocs.poetic.admin.ListNameImportExport;
import com.ocs.poetic.admin.UpdateUIResourcesProcess;
import com.ocs.util.StandardFormat;
import com.ocs.util.StringUtility;

/**
 * This calss represents cache of ListValues.
 * It caches localized descriptions and static lists
 *  
 * @author rdommata
 *
 */ 

/*
 * History:
 * 06-Mar-2023, ArifBasha Syed: Modified for the BI #7799 / Task #7839 - Automatic sorting of Product Line list values when new list value is added.
 * 13-Jul-2020, Jeevan Rao Lakkampelly: Modified as part of bug 5148. Instead of clearing cache at initial execution, using temporary collections then updating actual cache by clearing it when actually we need to update it. 
 * 18-Mar-2020, Kishore Vinjanampati: code clean up and performance improvement for the task #4566.
 * 04-Jun-2019, Sudheer Guntaka: Modified to use tenantStaticMessageMap in reset() method. (Bug# 3960)
 * 20-Mar-2019, Sudheer Guntaka: Modified for Task# 3779.
 * 15-Jun-2018, Kishore Vinjanampati: code clean up for closing the database connections properly.(Bug #2967)
 * 04-Sep-2017, Jeevan Rao Lakkampelly: Modified default constructor to not call load() and generateListValueFile() methods for installMode.
 * 30-Aug-2017, Jeevan Rao Lakkampelly: Modified For Task 1839 - Enhance AppServer to support multi tenants.
 * 19-Dec-2014, James Huang: OCS-2014-22086 / OTRS 10009947, LKP_STATIC_DATA_DETAIL has empty LANGUAGE_CODE after Poetic installation.
 * 06-Jun-2014, James Huang: Added log to help Poetic administrator monitor file copy in client systems.
 * 16-Apr-2014, Nagendra Yamali: Modified the insertListDetailForMappedTable() to replace the "missing variable" with their corresponding values while preparing the insert statement.
 * 11-Apr-2014, James Huang: OCS-2014-21812 / OTRS 10009357 complete fix. Updated method generateListValueFile.
 * 27-Mar-2014, James Huang: OCS-2014-21812 / OTRS 10009357, call lkpUpdateFilesProcess.run() to force multi-threading handling.
 * 05-Aug-2013, Jeevan Rao Lakkampelly: Modified to add updateCustomPropertiesCache() to update custom properties cache(OCS-2013-21557).
 * 19-Jun-2013, Jeevan Rao Lakkampelly: Modified getMappedDataList() to use correct key value to update mappedXMLList HashMap(OCS-2013-21437).
 * 26-Oct-2012, SVoodi: Modified for the Task RFC 1166 - Merging Poetic code EMS and EEMS.
 * 02-Apr-2012, STirumala: Added DISTINCT only for REPORT_SECURITY table as DISTINCT can't be used on NTEXT columns(USAGE_NOTES) - OCS-2012-20777.
 * 31-Jan-2012, STirumala:Modified code to not to populate descriptions when there is a localized description in lkp_static_data_detail. - OCS-2012-20649 
 * 18-May-2010, PThalluri: Modified the method getMappedDataList() to change the query for REPORT_SECURITY for setting localized descriptions and also modified key for mappedXMLList (OCS-2010-19640).
 * 25-Feb-2010, Aman Dagwar: Modified code to use existing AppServer flag to identify backapp - OCS-2010-19491. 
 * 18-Dec-2009, Aman Dagwar: Modified code to add nolock on list value detail query.
 * 28-Oct-2009, Tarun P: Fixed code to clear the mappedXMLList cache that maintains list values for all the lists that consists a mapping xml(OCS-2009-19207)
 * 01-Sep-2009, Aman Dagwar: Modified to fix ListValues "en" file creation to create as default - OCS-2009-19023.
 * 22-Jul-2009, Sridhar Tirumala: Modified code for Caching list values on Tomcat - Task 2359DV.
 * 17-Apr-2009, PThalluri: Updated the Copyright information (OCS-2009-18299).
 * 18-Feb-2009, Aman Dagwar: Modified to reset static message cache.
 * 08-Apr-2008, YWong: Modified to handle single quote in addInCriteriaSet (OCS-2007-15295).
 * 06-Dec-2006, Aman Dagwar: Added helper method to know whether the lkp static code is active or not (CO 1861).
 * 09-Jan-2007, YWong: Modified to use uppercase CODE as key to retrieve description from cache (OCS-2007-13495).
 * 07-Jul-2006, Kusum D'Monte: Modified for OCS-2006-12317. 
 */

class StaticListValuesCache {
	private Map<String, StaticList> staticListMap = new HashMap<String, StaticList>();
	private Map<String, StaticList> tempStaticListMap = new HashMap<String, StaticList>();
	private LinkedHashMap<String, String> localizedDescriptions = new LinkedHashMap<String, String>();
	private LinkedHashMap<String, String> tempLocalizedDescriptions = new LinkedHashMap<String, String>();
	final static public String defaultLanguageCode = "EN";
	final static public String KEY_SEPERATOR = "/#/";
	public HashMap<String, Message> localizedOnlyListsCache = new HashMap<String, Message>();
	private static HashMap<String, StaticListValuesCache> staticListValuesMap = new HashMap <String,StaticListValuesCache>();

	private HashMap<String, HashMap<String, StaticData>> mappedXMLList = new HashMap<String, HashMap<String, StaticData>>();
	private HashMap<String, HashMap<String, StaticData>> tempMappedXMLList = new HashMap<String, HashMap<String, StaticData>>();
	private HashMap<String,String> skinContextMap = null;
	
	private static final String LKP_RESOURCE_FILE_PREFIX = "ListValueResources";
	private static final String LKP_RESOURCE_FILE_EXTENSION = ".properties";
	private static final String TAG_SEPERATOR = ".";
	private final String LKP_RESOURCE_FILE_PATH = System.getProperty("user.dir")+System.getProperty("file.separator")+"lib"+System.getProperty("file.separator");
	private PreparedStatement insertLKPDetailPrepareStmt = null;
    private PreparedStatement updateLKPDetailPrepareStmt = null;

	/**
	 * default constructor  
	 */
	public StaticListValuesCache() {
		super();
		if(!AppServer.installMode){
			load(null);
			generateListValueFile(null);
		}
	}

	public static StaticListValuesCache getInstance(){
	    String tenantCode = AppServerThread.getCurrentThread().getTenantCode();
	    StaticListValuesCache staticValuesInstance = staticListValuesMap.get(tenantCode);
		if(staticValuesInstance==null){
			staticValuesInstance = new StaticListValuesCache();
		}
		return staticValuesInstance;
	}

	/**
	 * resets cache
	 */
	synchronized public boolean reset(FrameworkRequest request){
		String tenantCode = AppServerThread.getCurrentThread().getTenantCode();
		//staticListMap.clear();
		//localizedDescriptions.clear();
		if(StaticList.tenantStaticMessageMap.containsKey(tenantCode)) {
			StaticList.tenantStaticMessageMap.remove(tenantCode);
		}
		load(request);
		generateListValueFile(request);
		
		AppServer.logToServer(AppServer.NOTICE_CHANNEL, "The files will be used by the system.");
		updateCustomPropertiesCache();
		return copyFilestoWebServer(request);
	}

	public boolean copyFilestoWebServer(FrameworkRequest request) {
		boolean isFilesCopied = false;
		String lkpSourceDirectory = System.getProperty("user.dir") + System.getProperty("file.separator") + "lib" + System.getProperty("file.separator");
		String destinationDir = request.getProperty("LIST_VALUE_FILE_DIRECTORY");
		// See whether destination directory defined in web.xml is known and passed to a webapp.
		if (destinationDir.isEmpty() && StandardFormat.STANDARD_BOOLEAN_TRUE_FORMAT.equals(request.getProperty("IS_LIST_VALUE_PROPERTY_UPDATED"))){
			// This sometimes (but not always) happened in HP case, which is a mystery of HPP.
			// The destinationDir value is supposed to be sent from the UI to the webapp server.
			// If this did not happen for whatever reasons, copy will not happen, causing UI displaying old list values.
			
			// Here is a remedy to cope with that situation.
			// Find from AppServerConfiguration.properties. The configured value is expected to match the value of LIST_VALUE_FILE_DIRECTORY in web.xml.
			// The configuration is expected to be done on UI to ensure the configured value is for webapp purpose.
			// Suppose 2 Tomcats were running to support webapp1 (machine ID 01) and webappX (machine ID 02), then AppServerConfiguration.properties need these:
			// PoeticAppServer.listValueFileDirectoryForUI_01=value 1 from web.xml for webapp1
			// PoeticAppServer.listValueFileDirectoryForUI_02=value 2 from web.xml for webapp2
			// Note: value 1 and value 2 will be different.
			String webId = request.getProperty("WEB_ID").trim();
			if (!webId.isEmpty()){
				String configKey = "PoeticAppServer.listValueFileDirectoryForUI_" + webId;
				destinationDir = AppServer.getConfigProperty(configKey);
				AppServer.logToServer(AppServer.NOTICE_CHANNEL, configKey + "=" + destinationDir);
				if (destinationDir == null){
					destinationDir = "";
				}else{
					destinationDir = destinationDir.trim();
				}
			}
		}
		AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Attempted to copy list value resource files to destination " + destinationDir);
		if (!destinationDir.isEmpty()){
			UpdateUIResourcesProcess lkpUpdateFilesProcess = new UpdateUIResourcesProcess(destinationDir, lkpSourceDirectory, PoeticInstanceEntity.LKP_REFRESH_STATUS_CODE);
			lkpUpdateFilesProcess.copyFilesToWebServer();
			lkpUpdateFilesProcess.updateFileCopiedResourceStatus();
			//lkpUpdateFilesProcess.run();
			isFilesCopied = lkpUpdateFilesProcess.isFilesCopied();
			AppServer.logToServer(AppServer.NOTICE_CHANNEL, "copyFilestoWebServer : " + isFilesCopied);
		}
		return isFilesCopied;
	}

	/**
	 * Loads localizedDescriptions for active languages and contexts
	 */
	public void load(FrameworkRequest request){
		//Step1: load for Default language and default context.
		loadAllLocalizedDescriptions(null, null);
		//get all active contexts
		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField("LKP_STATIC_LIST","LIST_NAME");
		sb.addField("LKP_STATIC_LIST","MAPPING_XML");
		SelectStatement statement = sb.getStatement();
		AppServerThread th = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = th.getDataAccess("PoeticDB");		
		IResultSet rs = dataAccess.executeStatement(statement);
		StaticList staticList = null;
		//mappedXMLList.clear();
		try{
			while(rs.next()){
				String listName = rs.getColumn("LIST_NAME");
				String mappingXML = rs.getColumn("MAPPING_XML");
				staticList = new StaticList(listName);
				Message mappingXMLMessage = null;
				
				if (mappingXML != null && !mappingXML.isBlank()){
					mappingXMLMessage = StaticListEntity.getMappingXMLMesage(mappingXML);
					HashMap<String, StaticData> staticDataMap = getMappedDataList(listName,mappingXMLMessage);
					staticList.setStaticDataMap(staticDataMap);
					localizedOnlyListsCache.put(listName, mappingXMLMessage);
				}
				//staticListMap.put(listName, staticList);
				tempStaticListMap.put(listName, staticList);
			}
		} finally{
			if (rs != null) rs.close();
		}
		
		mappedXMLList.clear();
		mappedXMLList.putAll(tempMappedXMLList);
		tempMappedXMLList.clear();
		
		//Step2: load all languages for for Default context.
		ArrayList<String>  languageList = StaticListValuesCache.getActiveLanguages();
		languageList.remove(defaultLanguageCode);
		if(!languageList.isEmpty()){
			loadAllLocalizedDescriptions(languageList,null);
		}
		//Step3: load for all languages and non default contexts.
		ArrayList<String> contextList = StaticListValuesCache.getActiveContextes();
		contextList.remove(StaticLocalizationEntity.DEFAULT_CONTEXT_CODE);
		languageList.add(defaultLanguageCode);
		if (!contextList.isEmpty()){
			loadAllLocalizedDescriptions(languageList,contextList);
		}
		populateNonMappedDataList();
		loadSequenceMapForDefaultLanguage();
		loadSequenceMapForOtherLanguages(languageList);
		staticListMap.clear();
		staticListMap.putAll(tempStaticListMap);
		tempStaticListMap.clear();
		localizedDescriptions.clear();
		localizedDescriptions.putAll(tempLocalizedDescriptions);
		tempLocalizedDescriptions.clear();
	}

	private void loadAllLocalizedDescriptions(ArrayList<String> languageList, ArrayList<String> contextList) {
		//load localized descriptions for all active lanuages and contexts 
		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField("LKP_STATIC_DATA_DETAIL", "LIST_NAME");
		sb.addField("LKP_STATIC_DATA_DETAIL", "CODE");
		sb.addField("LKP_STATIC_DATA_DETAIL", "LANGUAGE_CODE");
		sb.addField("LKP_STATIC_DATA_DETAIL", "CONTEXT_CODE");
		sb.addField("LKP_STATIC_DATA_DETAIL", "LOCALIZED_DESCRIPTION");		
		CriteriaSet cr = sb.addWhereCriteriaSet();
		if (languageList == null){
			cr.addFieldCriteria("LKP_STATIC_DATA_DETAIL","LANGUAGE_CODE", defaultLanguageCode,sqlConstants.COMPARE_EQUAL_NO_CASE);
		}else{
			cr.addInCriteriaSetIgnoreCase("LKP_STATIC_DATA_DETAIL","LANGUAGE_CODE", languageList.toArray());
		}
		if (contextList == null){
			cr.addFieldCriteria("LKP_STATIC_DATA_DETAIL","CONTEXT_CODE", StaticLocalizationEntity.DEFAULT_CONTEXT_CODE,sqlConstants.COMPARE_EQUAL_NO_CASE);
		}else{
			cr.addInCriteriaSetIgnoreCase("LKP_STATIC_DATA_DETAIL","CONTEXT_CODE", contextList.toArray());
		}
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "CONTEXT_CODE");
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "LANGUAGE_CODE");
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "LIST_NAME");
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "DISPLAY_SEQUENCE");
		
		SelectStatement statement = sb.getStatement();
		AppServerThread appThread = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = appThread.getDataAccess("PoeticDB");		
		IResultSet rs = dataAccess.executeStatement(statement);
		String key = "";
		String value = "";
		try{
			while(rs.next()){
				key = 	rs.getColumn("LIST_NAME") + KEY_SEPERATOR + rs.getColumn("CODE") + KEY_SEPERATOR + rs.getColumn("CONTEXT_CODE") + KEY_SEPERATOR + rs.getColumn("LANGUAGE_CODE").toUpperCase();
				value = rs.getColumn("LOCALIZED_DESCRIPTION");
				//localizedDescriptions.put(key, value);
				tempLocalizedDescriptions.put(key, value);
			}
		} finally{
			if (rs != null) rs.close();
		}
	}

	private void populateNonMappedDataList(){

		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField("LKP_STATIC_DATA", "LIST_NAME");
		sb.addField("LKP_STATIC_DATA", "CODE");
		sb.addField("LKP_STATIC_DATA", "DATA1");
		sb.addField("LKP_STATIC_DATA", "DATA2");
		sb.addField("LKP_STATIC_DATA", "DATA3");
		sb.addField("LKP_STATIC_DATA", "IS_ACTIVE");
		sb.addOrderByField("LKP_STATIC_DATA", "LIST_NAME");
		sb.addOrderByField("LKP_STATIC_DATA", "DISPLAY_SEQUENCE");

		AppServerThread th = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = th.getDataAccess("PoeticDB");      
		IResultSet rs = dataAccess.executeStatement(sb.getStatement());
		StaticData staticData = null;
		String code = "";
		String listName = "";
		String previousListName = "";

		HashMap<String, StaticData> staticDataMap = new HashMap<String, StaticData>();
		try{
			while(rs.next()){
				listName = rs.getColumn("LIST_NAME");
				code = rs.getColumn("CODE");
				if (localizedOnlyListsCache.containsKey(listName)){
					continue;
				}
				if (previousListName.isEmpty()){
					previousListName = listName;
				}
				if (!listName.equals(previousListName)){
					//StaticList localStaticList = staticListMap.get(previousListName);
					StaticList localStaticList = tempStaticListMap.get(previousListName);
					if (localStaticList!=null){
						localStaticList.setStaticDataMap(staticDataMap);
						//staticListMap.put(previousListName, localStaticList);
						tempStaticListMap.put(previousListName, localStaticList);
					}
					staticDataMap = new HashMap<String, StaticData> ();
					previousListName = listName;
				}
				staticData = new StaticData(code, rs.getColumn("DATA1"), rs.getColumn("DATA2"), rs.getColumn("DATA3"));
				staticDataMap.put(code, staticData); 
			}
			//StaticList localStaticList = staticListMap.get(previousListName);
			StaticList localStaticList = tempStaticListMap.get(previousListName);
			if (localStaticList!=null){
				localStaticList.setStaticDataMap(staticDataMap);
				//staticListMap.put(previousListName, localStaticList);
				tempStaticListMap.put(previousListName, localStaticList);
			}
		} catch(Throwable te){
			AppServer.logToServer(AppServer.ERROR_CHANNEL, "Exception in populating LKP_STATIC_DATA records:", te);
		} finally{
			if (rs != null) rs.close();
		}
	}


	private HashMap<String, StaticData> getMappedDataList(String listName, Message mappingSchemeXMLMessage){
		HashMap<String, StaticData> staticDataMap = new HashMap<String, StaticData>();
		String code = mappingSchemeXMLMessage.getProperty("CODE");
		String data1 = mappingSchemeXMLMessage.getProperty("DATA1");
		String data2 = mappingSchemeXMLMessage.getProperty("DATA2");
		String data3 = mappingSchemeXMLMessage.getProperty("DATA3");
		//String isActive = mappingSchemeXMLMessage.getProperty("IS_ACTIVE");
		String localizedDescCol = mappingSchemeXMLMessage.getProperty("DESCRIPTION");
		String mappingTableName = mappingSchemeXMLMessage.getProperty("TABLE_NAME");
		String mappingReportName = mappingTableName + "." + listName;
		
		if (mappingTableName.isEmpty()) {
			return staticDataMap;
		//}else if(mappedXMLList.containsKey(mappingReportName)){
		}else if(tempMappedXMLList.containsKey(mappingReportName)){
			//If it is already queried once, return from cache instead of populating from DB.
			//return mappedXMLList.get(mappingReportName);
			return tempMappedXMLList.get(mappingReportName);
		}
		code = code.replaceAll(",",AppServer.getDatabaseAdapter("PoeticDB").getFunctionName("CONCAT"));
		
		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField(mappingTableName, code, String.class, "CODE");
		if(data1.isBlank()){
			sb.addField("", "NULL", String.class, "DATA1");
		}else{
			sb.addField(mappingTableName, data1, String.class, "DATA1");
		}
		if(data2.isBlank()){
			sb.addField("", "NULL", String.class, "DATA2");
		}else{
			sb.addField(mappingTableName, data2, String.class, "DATA2");
		}
		if(data3.isBlank()){
			sb.addField("", "NULL", String.class, "DATA3");
		}else{
			sb.addField(mappingTableName, data3, String.class, "DATA3");
		}
		sb.addField(mappingTableName, localizedDescCol, String.class, "LOCALIZED_DESCRIPTION");
		
		String databaseType="PoeticDB";

		if(mappingTableName.equals("REPORT_SECURITY")) {
			sb.setDistinct(true);
			sb.addJoin("REPORT_INFO", "REPORT_INFO_ID", "REPORT_SECURITY", "REPORT_INFO_ID");
			CriteriaSet cr = sb.addWhereCriteriaSet();			
			cr.addFieldCriteria("REPORT_INFO", "SECURITY_RESOURCE_NAME", listName);			
			databaseType="ReportDB";				
		}
		
		AppServerThread th = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = th.getDataAccess(databaseType);      
		IResultSet rs = dataAccess.executeStatement(createSelectStatement(databaseType, sb.getSelectStatement()));
		StaticData staticData = null;
		String key = "";
		String localizedDesc = "";
		String localizeCachedDesc = "";
		try{
			while(rs.next()){
				code = rs.getColumn("CODE");//.toUpperCase();
				localizedDesc = rs.getColumn("LOCALIZED_DESCRIPTION");
				staticData = new StaticData(code, rs.getColumn("DATA1"), rs.getColumn("DATA2"), rs.getColumn("DATA3"));
				staticDataMap.put(code, staticData); 
				//System.out.println("List Name: "+listName+"; Code: "+code);
				key = listName + KEY_SEPERATOR + code + KEY_SEPERATOR + StaticLocalizationEntity.DEFAULT_CONTEXT_CODE + KEY_SEPERATOR + defaultLanguageCode;
				//localizeCachedDesc = localizedDescriptions.get(key);
				localizeCachedDesc = tempLocalizedDescriptions.get(key);
	            if(localizeCachedDesc == null || localizeCachedDesc.isEmpty()){
	            	if(!mappingTableName.equals("REPORT_SECURITY")) {
		                prepareInsertUpdateStmt(true, listName, mappingSchemeXMLMessage);
		                insertListDetailForMappedTable(listName);
		                prepareInsertUpdateStmt(false, listName, mappingSchemeXMLMessage);                    
		                updateListDetailForMappedTable();
	            	}
	                //localizedDescriptions.put(key, rs.getColumn("LOCALIZED_DESCRIPTION"));
	            	tempLocalizedDescriptions.put(key, rs.getColumn("LOCALIZED_DESCRIPTION"));
	            }else if(!localizeCachedDesc.equals(localizedDesc)){
	            	if(!mappingTableName.equals("REPORT_SECURITY")) {
		                prepareInsertUpdateStmt(false, listName, mappingSchemeXMLMessage);                    
		                updateListDetailForMappedTable();
	            	}
	            	//Commented below line. Don't add Description as it is already populated from lkp_static_data_details
	                //localizedDescriptions.put(key, rs.getColumn("LOCALIZED_DESCRIPTION"));
	            }
			}
			if(insertLKPDetailPrepareStmt!=null || updateLKPDetailPrepareStmt!=null){
	            executeBatch();
	        }
		} finally{
			if (rs != null) rs.close();
			try{
				dataAccess.closeConnections();
			}catch(Exception e){
				// Do nothing
			}
		}
		
		//mappedXMLList.put(mappingReportName, staticDataMap);
		tempMappedXMLList.put(mappingReportName, staticDataMap);
		
		return staticDataMap;
	}

	/**
	 * @param listName list name
	 * @param code code
	 * @param contextCode context code
	 * @param languageCode language code
	 * @return returns localized description for given listName,code,contextCode 
	 * and languageCode.If not found gives description for default Language code.
	 * 
	 */
	public String getLocalizedDescription(String listName, String code, String contextCode, String languageCode){
		String localizedDescription = null;
		//if (code != null){
		//code = code.toUpperCase();
		//}
		//if no context use default
		if(contextCode == null || contextCode.isEmpty()){
			contextCode = StaticLocalizationEntity.DEFAULT_CONTEXT_CODE;
		}

		//	First try to get localizedDescription for given language and context
		String key = listName + KEY_SEPERATOR + code + KEY_SEPERATOR + contextCode + KEY_SEPERATOR + languageCode.toUpperCase();
		localizedDescription = (String)localizedDescriptions.get(key);

		//	If not found get from defaultLanguage in the given context
		if(localizedDescription == null){
			key = listName + KEY_SEPERATOR + code + KEY_SEPERATOR + contextCode + KEY_SEPERATOR + defaultLanguageCode;
		}
		localizedDescription = (String)localizedDescriptions.get(key);
		return localizedDescription == null?"":localizedDescription;
	}

	/**
	 * @return returns Array of activae localization language codes
	 */
	public static  ArrayList<String> getActiveLanguages(){
		ArrayList<String> languageList = new ArrayList<String>();
		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField("LKP_STATIC_DATA", "CODE");
		CriteriaSet cr = sb.addWhereCriteriaSet();
		cr.addFieldCriteria("LKP_STATIC_DATA","LIST_NAME", "LOCALIZATION_LANGUAGE");
		cr.addFieldCriteria("LKP_STATIC_DATA","IS_ACTIVE", "-1");
		SelectStatement statement = sb.getStatement();
		AppServerThread th = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = th.getDataAccess("PoeticDB");		
		IResultSet rs = dataAccess.executeStatement(statement);
		try{
			while(rs.next()){
				languageList.add(rs.getColumn("CODE"));//.toUpperCase());
			}
		} finally{
			if (rs != null) rs.close();
		}
		return languageList;
	}

	/**
	 * @return returns Array of activae context codes
	 */
	static public ArrayList<String> getActiveContextes(){
		ArrayList<String> contextList = new ArrayList<String>();
		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField("LKP_STATIC_DATA", "CODE");
		CriteriaSet cr = sb.addWhereCriteriaSet();
		cr.addFieldCriteria("LKP_STATIC_DATA","LIST_NAME", "CONTEXT_CODE");
		cr.addFieldCriteria("LKP_STATIC_DATA","IS_ACTIVE", "-1");
		SelectStatement statement = sb.getStatement();
		AppServerThread th = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = th.getDataAccess("PoeticDB");		
		IResultSet rs = dataAccess.executeStatement(statement);
		try{
			while(rs.next()){
				contextList.add(rs.getColumn("CODE"));
			}
		} finally{
			if (rs != null) rs.close();
		}
		return contextList;

	}

	private HashMap<String,String> getActiveSkinContextMap(){
		skinContextMap = new HashMap<String,String>();

		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField("LKP_STATIC_DATA", "CODE");
		sb.addField("LKP_STATIC_DATA", "DATA1");
		CriteriaSet cr = sb.addWhereCriteriaSet();
		cr.addFieldCriteria("LKP_STATIC_DATA","LIST_NAME", "SKIN_NAME");
		cr.addFieldCriteria("LKP_STATIC_DATA","IS_ACTIVE", "-1");
		SelectStatement statement = sb.getStatement();
		AppServerThread th = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = th.getDataAccess("PoeticDB");		
		IResultSet rs = dataAccess.executeStatement(statement);
		try{
			while(rs.next()){
				skinContextMap.put(rs.getColumn("CODE"),rs.getColumn("DATA1"));
			}
		} finally{
			if (rs != null) rs.close();
			try{
				dataAccess.closeConnections();
			}catch(Exception e){
				// Do nothing
			}
		}
		return skinContextMap;
	}

	private void generateListValueFile(FrameworkRequest request){
		String serverIPAddress = "";
    	String serverIPAddr = AppServer.getConfigProperty("PoeticAppServer.IPAddress");
    	try {
	    	//When the value of PoeticAppServer.IPAddress is configured as LOCALHOST, then get the local IP Address.
	    	if(serverIPAddr != null && serverIPAddr.equalsIgnoreCase("LOCALHOST")) {
	    		InetAddress ip = Inet4Address.getLocalHost();
	    		serverIPAddress = ip.getHostAddress();
	    	} else {
	    		serverIPAddress = serverIPAddr;
	    	}
    	} catch (Exception e) {}
    	
		String instanceName = AppServer.getConfigProperty("PoeticAppServer.ClientRefId") + ":" + serverIPAddress
		+ ":" + AppServer.getConfigProperty("PoeticAppServer.IPPort");
		//String instanceName = "publisher:192.168.67.157:5866";
		String isForceCacheReset = "";
		String webId = "";
		if (request != null){
			webId = request.getProperty("WEB_ID").trim();
			isForceCacheReset = request.getProperty("FORCE_CACHE_RESET");
			if (webId.isEmpty()){
				// This sometimes (but not always) happened in HP case. How those multiple servers were configured and used are difficult to predict.
				// Sometimes the client would add a server and then remove. But later added again with possible modified configuration. As a result,
				// Table POETIC_INSTANCE will have many irrelevant records, which might cause the troubles.
				// Also because no one can access the client network and database, it is difficult to troubleshooting.
				// Luckily enough, we were able to get the database records at one point. Through reading the server log, we observed that even though one server (instance)
				// was regarded as a backapp, in the database, it had a web identifier, which was actually a webapp. As a result, when user reset cache through this server,
				// list values on UI should be refreshed, rather than being ignored.
				boolean isWebApp = false;
				
				SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
				sb.setNoLock(true);
				sb.addField("POETIC_INSTANCE","WEBSERVER_IDENTIFIER");
				
				CriteriaSet cr = sb.addWhereCriteriaSet();
				cr.addFieldCriteria("POETIC_INSTANCE","INSTANCE_NAME", instanceName, sqlConstants.COMPARE_EQUAL_NO_CASE);
				
				SelectStatement statement = sb.getStatement();
				AppServerThread th = (AppServerThread)Thread.currentThread();
				IDataAccess dataAccess = th.getDataAccess("PoeticDB");		
				IResultSet rs = dataAccess.executeStatement(statement);
				try{
					while (rs.next()){
						webId = rs.getColumn("WEBSERVER_IDENTIFIER");
						if (webId != null && !webId.isBlank()){
							request.setProperty("WEB_ID", webId);
							isWebApp = true;
							isForceCacheReset = StandardFormat.STANDARD_BOOLEAN_TRUE_FORMAT;
							AppServer.logToServer(AppServer.NOTICE_CHANNEL, instanceName + " is a webapp server (" + webId + ") to refresh the list values.");
							break;
						}
					}
				}finally{
					if (rs != null) rs.close();
					try{
						dataAccess.closeConnections();
					}catch(Exception e){
						// Do nothing
					}
				}
				
				// This is a BackApp, do NOT generate List value files on start-up
				if (!isWebApp){
					AppServer.logToServer(AppServer.NOTICE_CHANNEL, "This is a backapp server. Since web server is not identified, set LKP_REFRESH_STATUS_CODE to null for instance " + instanceName);
					StaticListProcess.setListValueRefreshStatus(null, instanceName);
					return;
				}
			}
		}
		
		if (request==null || isForceCacheReset.equals(StandardFormat.STANDARD_BOOLEAN_TRUE_FORMAT)){
			File listValueFileDirectory = new File(LKP_RESOURCE_FILE_PATH + File.separator);
			//Verify if there is any file in LKP_RESOURCE_FILE_PATH with file prefix LKP_RESOURCE_FILE_PREFIX
			if (!listValueFileDirectory.isDirectory()) {
				AppServer.logToServer(AppServer.ERROR_CHANNEL, LKP_RESOURCE_FILE_PATH + " is not a valid directory.");
				listValueFileDirectory = null;
				return;
			} else {
				//If file is found, delete file
				String[] fileList = listValueFileDirectory.list();
				AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Files found: " + fileList.length);
				if (fileList.length>0){
					AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Begin removing old list value resource files in folder " + LKP_RESOURCE_FILE_PATH);
					for(int i = 0; i < fileList.length; i++) {
						String fileName = fileList[i];
						String fileNameToStartWith = "";
						if(AppServer.isPoeticSaaS){
							fileNameToStartWith = AppServerThread.getCurrentThread().getTenantCode()+"_"+LKP_RESOURCE_FILE_PREFIX;
						}else{
							fileNameToStartWith = LKP_RESOURCE_FILE_PREFIX;
						}
						if (fileName.startsWith(fileNameToStartWith)){
							File fileToDelete = new File(LKP_RESOURCE_FILE_PATH + File.separator+ fileName);
							if (fileToDelete!=null && fileToDelete.exists()) {
								boolean isDeleted = fileToDelete.delete();
								if (isDeleted){
									AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Removed old list value resource file: " + fileName);
								}else{
									AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Failed to removed old list value resource file: " + fileName);
								}
							}
						}
					}
					AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Finished removing old list value resource files in folder " + LKP_RESOURCE_FILE_PATH);
				}
			}
			//get the skin to context mapping
			getActiveSkinContextMap();
			try{
				writeListValueToPropertiesFile();
				if (request != null){
					request.setProperty("IS_LIST_VALUE_PROPERTY_UPDATED", StandardFormat.STANDARD_BOOLEAN_TRUE_FORMAT);
				}
			}catch(Throwable te){
				AppServer.logToServer(AppServer.ERROR_CHANNEL, "Failed to create Lkp Resource files. writeListValueToPropertiesFile()",te);
			}

			//Update poetic instance to set status code to files are created.
			StaticListProcess.setListValueRefreshStatus(PoeticInstanceEntity.LKP_REFRESH_STATUS_FILECREATE, instanceName);
		}else{
			AppServer.logToServer(AppServer.NOTICE_CHANNEL, "There is no special logic for generateListValueFile for instance " + instanceName);
		}
	}

	/**
	 * @param listName list name
	 * @param code code
	 * @return true if list name and code is valid else false
	 */
	public boolean isCodeValid(String listName, String code){
		//if (code != null){
		//code = code.toUpperCase();
		//}
		getStaticListObject(listName);
		String key = listName + KEY_SEPERATOR + code + KEY_SEPERATOR + 	StaticLocalizationEntity.DEFAULT_CONTEXT_CODE + KEY_SEPERATOR + defaultLanguageCode;
		return (localizedDescriptions.get(key) != null);
	}

	/**
	 * @param listName list name
	 * @param code code
	 * @return true if list name and code is valid else false
	 */
	public boolean isCodeActive(String listName, String code, String contextCode, String languageCode){
		//if (code != null){
		//code = code.toUpperCase();
		//}
		StaticList staticList = getStaticListObject(listName);
		return staticList.isCodeActive(code,contextCode,languageCode);
	}

	/**
	 * @param response PoeticResponse in which list will be added
	 * @param listName lsit name
	 * @param contextCode conext code
	 * @param languageCode lanaguage code
	 * @param selectonPropertyName selection property name
	 * @param selectionPropertyValue selection property value
	 * @param includeAllProperties wether to include DATA1,DATA2,DATA3 in response
	 * @param includeInactive include inactive codes in response
	 */
	public ArrayList<Message> getListValues(PoeticResponse response, String listName, String contextCode, String languageCode, Map selectionProperties, String selectionValuesString, boolean includeAllProperties, boolean includeInactive){
		StaticList staticList = getStaticListObject(listName);
		return staticList.getListValues(response, contextCode, languageCode, selectionProperties, selectionValuesString, includeAllProperties, includeInactive);
	}

	/**
	 * @param listName list name
	 * @param propertyName property name
	 * @param propertyValue property value
	 * @return code for given list name, property name and property value
	 */
	public String getStaticListCodeForCustomProperty(
			String listName,
			String propertyName,
			String propertyValue){
		StaticList staticList = getStaticListObject(listName);
		return staticList.getStaticListCodeForCustomProperty(propertyName, propertyValue);
	}
	
	/**
	 * @param listName list name
	 * @param propertyName property name
	 * @param propertyValue property value
	 * @return Message for given list name, property name and property value
	 */
	public Message getStaticListData3ForCustomProperty(
			String listName,
			String propertyName,
			String propertyValue){
		StaticList staticList = getStaticListObject(listName);
		return staticList.getStaticListData3ForCustomProperty(propertyName, propertyValue);
	}

	/**
	 * @param listName list name
	 * @param code code
	 * @param propertyName property name
	 * @return returns value for property name for given list name, code 
	 */
	public String getPropertyValueCode(String listName, String code, String propertyName){
		StaticList staticList = getStaticListObject(listName);
		return staticList.getPropertyValueCode(code, propertyName);
	}

	/**
	 * Retrives StaticList Object for given list name.Creates new if not exist
	 * @param listName
	 * @return StaticList Object for given list name.Creates new if not exist.
	 */
	private StaticList getStaticListObject(String listName){
		StaticList staticList = (StaticList)staticListMap.get(listName);
		if (staticList == null){
			staticList = new StaticList(listName);
			staticListMap.put(listName, staticList);
		}
		return staticList;
	}

	/**
	 * Loads sequenceMap of Codes for default context and default languge into sequenceMap
	 * for this list
	 */
	private void loadSequenceMapForDefaultLanguage(){
		HashMap<String, ArrayList<String>> sequenceMap = new HashMap<String, ArrayList<String>> ();
		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField("LKP_STATIC_DATA_DETAIL", "CODE");
		sb.addField("LKP_STATIC_DATA_DETAIL", "LIST_NAME");
		sb.addField("LKP_STATIC_DATA_DETAIL", "LOCALIZED_DESCRIPTION");
		sb.addField("LKP_STATIC_DATA_DETAIL", "IS_ACTIVE");
		CriteriaSet cr = sb.addWhereCriteriaSet();
		cr.addFieldCriteria("LKP_STATIC_DATA_DETAIL","LANGUAGE_CODE", StaticListValuesCache.defaultLanguageCode, sqlConstants.COMPARE_EQUAL_NO_CASE);
		cr.addFieldCriteria("LKP_STATIC_DATA_DETAIL","CONTEXT_CODE", StaticLocalizationEntity.DEFAULT_CONTEXT_CODE, sqlConstants.COMPARE_EQUAL_NO_CASE);
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "LIST_NAME");
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "DISPLAY_SEQUENCE");
		SelectStatement statement = sb.getStatement();
		AppServerThread th = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = th.getDataAccess("PoeticDB");		
		IResultSet rs = dataAccess.executeStatement(statement);
		String code = "";
		ArrayList<String> sortedCodeList = new ArrayList<String>();
		String listName = "";
		String previousListName = "";
		String key ="";
		boolean isActive = false;
		HashMap<String, String> productLineCodeDescriptionMap = new HashMap<String, String> ();
		boolean canSortProductLineByDescAlphabetically = StandardFormat.STANDARD_BOOLEAN_TRUE_FORMAT.equals(RegistryMaintenanceProcess.getRegistryNodeValue("/INTERFACE/PRODUCT", "SORT_PRODUCT_LINE_ALPHABETICALLY_BY_DESC"));
		String localizedDescription ="";
		try{
			while(rs.next()){
				listName = rs.getColumn("LIST_NAME");//.toUpperCase();
				code = rs.getColumn("CODE");
				localizedDescription = rs.getColumn("LOCALIZED_DESCRIPTION"); 
				isActive = rs.getColumn("IS_ACTIVE").equals(StandardFormat.STANDARD_BOOLEAN_TRUE_FORMAT)?true:false;
				//key = 	listName + KEY_SEPERATOR + code + KEY_SEPERATOR + StaticLocalizationEntity.DEFAULT_CONTEXT_CODE + KEY_SEPERATOR + defaultLanguageCode;
				//localizedDescriptions.put(key, rs.getColumn("LOCALIZED_DESCRIPTION"));
				if (previousListName.isEmpty()){
					previousListName = listName;
				}
				if (!listName.equals(previousListName)){

					//Sort the PRODUCT_LINE LIST by Description (Alphabetically)
					if(canSortProductLineByDescAlphabetically) {
						if(!previousListName.isBlank() && previousListName.equalsIgnoreCase("PRODUCT_LINE") && !productLineCodeDescriptionMap.isEmpty()) {
							LinkedHashMap<String, String> productLineCodeDescriptionSortedMap = sortProductLineByDescription(productLineCodeDescriptionMap);
							Set<String> sortedProductLineCodeList = productLineCodeDescriptionSortedMap.keySet();
							sortedCodeList = new ArrayList<>(sortedProductLineCodeList);							
						}						
					}

					sequenceMap.put(getDefaultKey(), sortedCodeList);
					//StaticList localStaticList = staticListMap.get(previousListName)!=null?staticListMap.get(previousListName):new StaticList(previousListName);
					StaticList localStaticList = tempStaticListMap.get(previousListName)!=null?tempStaticListMap.get(previousListName):new StaticList(previousListName);
					localStaticList.setSequenceMap(sequenceMap);
					//staticListMap.put(previousListName, localStaticList);
					tempStaticListMap.put(previousListName, localStaticList);
					previousListName = listName;
					sortedCodeList = new ArrayList<String>();
					sequenceMap = new HashMap<String, ArrayList<String>> ();
				}
				
				if (isActive) {
					sortedCodeList.add(code);
					if(canSortProductLineByDescAlphabetically && listName.equalsIgnoreCase("PRODUCT_LINE")) {
						productLineCodeDescriptionMap.put(code, localizedDescription);
					}					
				}
			}
			sequenceMap.put(getDefaultKey(), sortedCodeList);
			//StaticList localStaticList = staticListMap.get(previousListName)!=null?staticListMap.get(previousListName):new StaticList(previousListName);
			StaticList localStaticList = tempStaticListMap.get(previousListName)!=null?tempStaticListMap.get(previousListName):new StaticList(previousListName);
			localStaticList.setSequenceMap(sequenceMap);
			//staticListMap.put(previousListName, localStaticList);
			tempStaticListMap.put(previousListName, localStaticList);
		} finally{
			if (rs != null) rs.close();
		}
	}

	private LinkedHashMap<String, String> sortProductLineByDescription(HashMap<String, String> productLineCodeDescriptionMap) {
		LinkedHashMap<String, String> productLineCodeDescriptionSortedMap = new LinkedHashMap<String, String> ();
		ArrayList<String> productLineDescList = new ArrayList<>();

		for (Map.Entry<String, String> entry : productLineCodeDescriptionMap.entrySet()){
			productLineDescList.add(entry.getValue());
		}

		productLineDescList.sort(String::compareToIgnoreCase);

		for (String productLineDesc : productLineDescList) {
			for (Map.Entry<String, String> entry : productLineCodeDescriptionMap.entrySet()) {
				if (entry.getValue().equals(productLineDesc)) {
					productLineCodeDescriptionSortedMap.put(entry.getKey(), productLineDesc);
				}
			}
		}
		return productLineCodeDescriptionSortedMap;
	}

	/**
	 * Loads sequenceMap of Codes for default context and default languge into sequenceMap
	 * for this list and given context Code
	 * @param contextCode
	 */
	private void loadSequenceMapForOtherLanguages(ArrayList<String> languageList){
		//remove default language for default context 
		languageList.remove(defaultLanguageCode);
		if (languageList.isEmpty()) {
			return;
		}
		SelectStatementBuilder sb = StatementBuilder.getSelectStatementBuilder();
		sb.setNoLock(true);
		sb.addField("LKP_STATIC_DATA_DETAIL", "LIST_NAME");
		sb.addField("LKP_STATIC_DATA_DETAIL", "CONTEXT_CODE");
		sb.addField("LKP_STATIC_DATA_DETAIL", "LANGUAGE_CODE");
		sb.addField("LKP_STATIC_DATA_DETAIL", "CODE");
		sb.addField("LKP_STATIC_DATA_DETAIL", "LOCALIZED_DESCRIPTION");
		CriteriaSet cr = sb.addWhereCriteriaSet();
		cr.addInCriteriaSetIgnoreCase("LKP_STATIC_DATA_DETAIL","LANGUAGE_CODE", languageList.toArray());
		cr.addFieldCriteria("LKP_STATIC_DATA_DETAIL", "IS_ACTIVE",StandardFormat.STANDARD_BOOLEAN_TRUE_FORMAT);
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "LANGUAGE_CODE", sqlConstants.SORT_ASCENDING);
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "CONTEXT_CODE", sqlConstants.SORT_ASCENDING);
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "LIST_NAME", sqlConstants.SORT_ASCENDING);
		sb.addOrderByField("LKP_STATIC_DATA_DETAIL", "DISPLAY_SEQUENCE", sqlConstants.SORT_ASCENDING);
		SelectStatement statement = sb.getStatement();
		AppServerThread th = (AppServerThread)Thread.currentThread();
		IDataAccess dataAccess = th.getDataAccess("PoeticDB");		
		IResultSet rs = dataAccess.executeStatement(statement);
		String code = "";
		ArrayList<String> sortedCodeList = new ArrayList<String>();
		String prevLanguageCode = "";
		String languageCode = "";
		String listName = "";
		String previousListName = "";
		String contextCode = "";
		String previousContextCode = "";
		String key,previousKey = "";
		ArrayList<String> defaultLangSequenceMapCopy = null;
		HashMap<String, ArrayList<String>> sequenceMap = null;
		ArrayList<String> defaultLangSequenceMap = null;
		StaticList localStaticList = null;
		HashMap<String, String> defaultProductLineCodeDescMap = null;
		HashMap<String, String> defaultProductLineCodeDescMapCopy = null;
		boolean canSortProductLineByDescAlphabetically = StandardFormat.STANDARD_BOOLEAN_TRUE_FORMAT.equals(RegistryMaintenanceProcess.getRegistryNodeValue("/INTERFACE/PRODUCT", "SORT_PRODUCT_LINE_ALPHABETICALLY_BY_DESC"));
		String localizedDescription ="";
		try{
			while(rs.next()){
				code = rs.getColumn("CODE");
				localizedDescription = rs.getColumn("LOCALIZED_DESCRIPTION");
				languageCode = rs.getColumn("LANGUAGE_CODE").toUpperCase();
				listName = rs.getColumn("LIST_NAME");
				if (previousListName.isEmpty()){
					previousListName = listName;
				}				
				contextCode = rs.getColumn("CONTEXT_CODE");
				key = listName + KEY_SEPERATOR + contextCode + KEY_SEPERATOR + languageCode;
				//localizedDescriptions.put(key, rs.getColumn("LOCALIZED_DESCRIPTION"));
				if (!key.equals(previousKey)){
					if (!previousKey.isEmpty()){
						//Moved to next List, set previous sequenceMap to cache before updating the next List sequenceMap.
						if (defaultLangSequenceMapCopy!=null){
							ListIterator<String> it = defaultLangSequenceMapCopy.listIterator();
							if (it!=null){
								while(it.hasNext()){
									sortedCodeList.add(it.next());
								}
							}
						}
						//Sort the PRODUCT_LINE LIST by Description (Alphabetically)
						if(canSortProductLineByDescAlphabetically) {
							if(!previousListName.isBlank() && previousListName.equalsIgnoreCase("PRODUCT_LINE") 
									&& defaultProductLineCodeDescMapCopy != null 
									&& !defaultProductLineCodeDescMapCopy.isEmpty()) {
								LinkedHashMap<String, String> productLineCodeDescriptionSortedMap = sortProductLineByDescription(defaultProductLineCodeDescMapCopy);
								Set<String> sortedProductLineCodeList = productLineCodeDescriptionSortedMap.keySet();
								sortedCodeList = new ArrayList<>(sortedProductLineCodeList);	
								//Nullify the cloned map after sorting the descriptions for each language code
								defaultProductLineCodeDescMapCopy = null;
							}
						}
						sequenceMap.put(previousContextCode + KEY_SEPERATOR + prevLanguageCode, sortedCodeList);
						defaultLangSequenceMapCopy = null;
						if (localStaticList!=null){
							localStaticList.setSequenceMap(sequenceMap);
							//staticListMap.put(previousListName, localStaticList);
							tempStaticListMap.put(previousListName, localStaticList);
						}
						sortedCodeList = new ArrayList<String>();
						//prevLanguageCode = "";
						//previousContextCode = "";
					}
					//localStaticList = staticListMap.get(listName);
					localStaticList = tempStaticListMap.get(listName);
					if (localStaticList==null){
						continue;
					}else{
						sequenceMap = localStaticList.getSequenceMap();
						defaultLangSequenceMap = (ArrayList<String>)sequenceMap.get(getDefaultKey());
						if (defaultLangSequenceMap!=null){
							defaultLangSequenceMapCopy = (ArrayList<String>)defaultLangSequenceMap.clone();
							if(canSortProductLineByDescAlphabetically) {
								if(listName.equalsIgnoreCase("PRODUCT_LINE")) {
									if(defaultProductLineCodeDescMap == null) {
										//Build the map for the first time
										defaultProductLineCodeDescMap = new HashMap<String, String> ();
										if (tempLocalizedDescriptions != null && defaultLangSequenceMapCopy != null){
											for (String productLineCode : defaultLangSequenceMapCopy){
												String productLineKey = listName + KEY_SEPERATOR + productLineCode + KEY_SEPERATOR + StaticLocalizationEntity.DEFAULT_CONTEXT_CODE + KEY_SEPERATOR + defaultLanguageCode;
												String productLineDesc = tempLocalizedDescriptions.get(productLineKey);
												defaultProductLineCodeDescMap.put(productLineCode, productLineDesc);
											}										
										}
										//Do not build the map for every language code, just use the cloned map.
										defaultProductLineCodeDescMapCopy = (HashMap<String, String>)defaultProductLineCodeDescMap.clone();
									} else {
										//Do not build the map for every language code, just use the cloned map.
										defaultProductLineCodeDescMapCopy = (HashMap<String, String>)defaultProductLineCodeDescMap.clone();
									}
								} 
							}
						}
					}
					previousKey = key;
					previousListName = listName;
				}
				sortedCodeList.add(code);
				if(canSortProductLineByDescAlphabetically) { 
					if(listName.equalsIgnoreCase("PRODUCT_LINE") && defaultProductLineCodeDescMapCopy != null 
							&& !defaultProductLineCodeDescMapCopy.isEmpty()) {
						//update the default map with the localized text
						defaultProductLineCodeDescMapCopy.put(code, localizedDescription);
					}
				}
				
				//remove from default
				if (defaultLangSequenceMapCopy!=null){
					defaultLangSequenceMapCopy.remove(code);
				}
				prevLanguageCode = languageCode;
				previousContextCode = contextCode;
			}
		}catch(Throwable te){
			AppServer.logToServer(AppServer.ERROR_CHANNEL, "Exception in loading LKP_STATIC_DATA_DETAIL records:", te);
		} finally{
			if (rs != null) rs.close();
		}
		//add the last one
		//add the code which does not exist in this language from default
		if (defaultLangSequenceMapCopy != null) {
			ListIterator<String> it = defaultLangSequenceMapCopy.listIterator();
			while(it.hasNext()){
				sortedCodeList.add(it.next());
			}
		}
		if (sortedCodeList != null && !sortedCodeList.isEmpty() && sequenceMap!=null) {
			sequenceMap.put(contextCode + KEY_SEPERATOR + languageCode , sortedCodeList);
			localStaticList.setSequenceMap(sequenceMap);
			//staticListMap.put(listName, localStaticList);
			tempStaticListMap.put(listName, localStaticList);
		}
	}

	/**
	 * @return returns default key
	 */
	private String getDefaultKey(){
		return StaticLocalizationEntity.DEFAULT_CONTEXT_CODE + KEY_SEPERATOR +  defaultLanguageCode;
	}

	private void writeListValueToPropertiesFile(){
		String fileName="";

		Properties propFile = new Properties();
		ArrayList<String> localListName = new ArrayList<String>();
		String currentKeyFileName = "";
		String previousKeyFileName = "";
		String skinName = "";
		
		AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Start creating list value resource files into " + LKP_RESOURCE_FILE_PATH);
		for (String localizedDescriptionKey:localizedDescriptions.keySet()) {
			String[] delimitedList = localizedDescriptionKey.split(KEY_SEPERATOR);
			String listName = delimitedList[0];
			String listCode = delimitedList[1];
			String contextCode = delimitedList[2];
			String languageCode = delimitedList[3];
			skinName = skinContextMap.get(contextCode);

			if (skinName == null || skinName.isEmpty()){
				currentKeyFileName = languageCode.toLowerCase();
			}else{
				currentKeyFileName = languageCode.toLowerCase() + "_" + skinName;
			}

			if(!currentKeyFileName.equals(previousKeyFileName) && !previousKeyFileName.isEmpty()){
				if (previousKeyFileName.equalsIgnoreCase(defaultLanguageCode)){
					if(AppServer.isPoeticSaaS){
						fileName = AppServerThread.getCurrentThread().getTenantCode()+"_"+LKP_RESOURCE_FILE_PREFIX + LKP_RESOURCE_FILE_EXTENSION;
					}else{
						fileName = LKP_RESOURCE_FILE_PREFIX + LKP_RESOURCE_FILE_EXTENSION;
					}
				} else {
					if(AppServer.isPoeticSaaS){
						fileName = AppServerThread.getCurrentThread().getTenantCode()+"_"+LKP_RESOURCE_FILE_PREFIX + "_" + previousKeyFileName  + LKP_RESOURCE_FILE_EXTENSION;
					}else{
						fileName = LKP_RESOURCE_FILE_PREFIX + "_" + previousKeyFileName  + LKP_RESOURCE_FILE_EXTENSION;
					}
				}
				fileName = LKP_RESOURCE_FILE_PATH + fileName;
				OutputStreamWriter staticDataWriter = null;
				try {
					staticDataWriter = new OutputStreamWriter(new FileOutputStream(fileName), System.getProperty("file.encoding"));
					propFile.store(staticDataWriter, "");
					AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Created list value resource file: " + fileName);
				} catch(Throwable te){
					AppServer.logToServer(AppServer.ERROR_CHANNEL, "Failed to create Lkp Resource files: " + currentKeyFileName,te);
				} finally{
					if (staticDataWriter != null){
						try {
							staticDataWriter.close();
						} catch (IOException ioe){
							// Nothing can be done.
						}
					}
				}
				localListName = new ArrayList<String>();
				propFile = new Properties();
			}
			StaticList localStaticList = staticListMap.get(listName);
			if (localStaticList==null){
				continue;
			}
			previousKeyFileName = currentKeyFileName;
			//previousLanguage = languageCode;
			
			HashMap<String,StaticData> staticDataMap = localStaticList.getStaticDataMap();
			HashMap<String, ArrayList<String>> sequenceMap = localStaticList.getSequenceMap();
			
			String localizedDescription = (String)localizedDescriptions.get(localizedDescriptionKey);
			if (localizedDescription==null || localizedDescription.isEmpty()){
				String templocalizedDescKey = 	listName + KEY_SEPERATOR + listCode + KEY_SEPERATOR + StaticLocalizationEntity.DEFAULT_CONTEXT_CODE + KEY_SEPERATOR + defaultLanguageCode;
				localizedDescription = (String)localizedDescriptions.get(templocalizedDescKey);
			}
			if (localizedDescription!=null && !localizedDescription.isEmpty()){
				String tagKey = listName + TAG_SEPERATOR + listCode;
				propFile.setProperty(tagKey, localizedDescription);
				StaticData staticData = staticDataMap.get(listCode);
				if (staticData != null){
					String data1 = staticData.getData1();
					String data2 = staticData.getData2();
					String data3 = staticData.getData3();
					if (!data1.isEmpty()){
						propFile.setProperty(tagKey + TAG_SEPERATOR + StaticData.DATA1, data1);
					}
					if (!data2.isEmpty()){
						propFile.setProperty(tagKey + TAG_SEPERATOR + StaticData.DATA2, data2);
					}
					if (!data3.isEmpty()){
						propFile.setProperty(tagKey + TAG_SEPERATOR + StaticData.DATA3, data3);
					}
				}
			}
			
			//Get the display sequence for this list name and add a tag in properties file
			String sequenceKey = contextCode + KEY_SEPERATOR + languageCode;
			ArrayList<String> sortedCodeList = sequenceMap.get(sequenceKey);

			if (sortedCodeList==null) {
				sequenceKey = StaticLocalizationEntity.DEFAULT_CONTEXT_CODE + KEY_SEPERATOR + defaultLanguageCode;
				sortedCodeList = sequenceMap.get(sequenceKey);
			}
			if (sortedCodeList!=null) {
				if (!localListName.contains(listName)){
					propFile.setProperty(listName, StringUtility.arrayListToDelimitedString(sortedCodeList, ","));
					localListName.add(listName);
				}
			}
		}
		
		if (!currentKeyFileName.isEmpty()){
			if (currentKeyFileName.equalsIgnoreCase(defaultLanguageCode)){
				if(AppServer.isPoeticSaaS){
					fileName = AppServerThread.getCurrentThread().getTenantCode()+"_"+LKP_RESOURCE_FILE_PREFIX + LKP_RESOURCE_FILE_EXTENSION;
				}else{
					fileName = LKP_RESOURCE_FILE_PREFIX + LKP_RESOURCE_FILE_EXTENSION;
				}
			}else{
				if(AppServer.isPoeticSaaS){
					fileName = AppServerThread.getCurrentThread().getTenantCode()+"_"+LKP_RESOURCE_FILE_PREFIX + "_" + currentKeyFileName + LKP_RESOURCE_FILE_EXTENSION;
				}else{
					fileName = LKP_RESOURCE_FILE_PREFIX + "_" + currentKeyFileName + LKP_RESOURCE_FILE_EXTENSION;
				}
			}
			fileName = LKP_RESOURCE_FILE_PATH + fileName;
			OutputStreamWriter staticDataWriter = null;
			try {
				staticDataWriter = new OutputStreamWriter(new FileOutputStream(fileName), System.getProperty("file.encoding"));
				propFile.store(staticDataWriter, "");
				AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Created list value resource file: " + fileName);
			} catch(Throwable te){
				AppServer.logToServer(AppServer.ERROR_CHANNEL, "Failed to create Lkp Resource files: " + currentKeyFileName,te);
			} finally{
				if (staticDataWriter != null){
					try {
						staticDataWriter.close();
					} catch (IOException ioe){
						// Nothing can be done.
					}
				}
			}
		}
		AppServer.logToServer(AppServer.NOTICE_CHANNEL, "Finished creating list value resource files into " + LKP_RESOURCE_FILE_PATH);
	}

	public SelectStatement createSelectStatement(String databaseConfigName, String sqlSelect) {
		String URL = AppServer.getConfigProperty(databaseConfigName + ".URL");
		String userID = AppServer.getConfigProperty(databaseConfigName + ".UserID");
		String password = AppServer.getConfigProperty(databaseConfigName + ".Password");
//		String URL ="jdbc:inetdae7:USDED-DEVSQL1\\DEV2012?database=POETICDATABASE";
//		String userID = "poetic_dev";
//		String password = "poetic_dev";
		return new SelectStatement(databaseConfigName, URL, userID, password, sqlSelect);
	}
	
    private void prepareInsertUpdateStmt(boolean insert, String listName, Message mappingXMLMessage){
        if(insert == true && insertLKPDetailPrepareStmt != null){
            return;
        }
        if(insert== false && updateLKPDetailPrepareStmt != null){
            return;
        }
        
        String tableName = mappingXMLMessage.getProperty("TABLE_NAME");
        String code = mappingXMLMessage.getProperty("CODE");
        code = code.replaceAll(",",AppServer.getDatabaseAdapter("PoeticDB").getFunctionName("CONCAT"));
        String localizedDescCol = mappingXMLMessage.getProperty("DESCRIPTION");
        String isActiveCol = mappingXMLMessage.getProperty("IS_ACTIVE");
        String isActiveColValue = mappingXMLMessage.getProperty("ACTIVE_STATUS_VALUE");
        
        if(isActiveColValue == null || isActiveColValue.isEmpty()){
            isActiveColValue = StaticLocalizationEntity.ACTIVE;
        }
        String updateLKPStaticDetailSql = ListNameImportExport.getUpdateLKPStaticDetailSql(listName, tableName,code,localizedDescCol,isActiveCol,isActiveColValue);
        String insertLKPDetailSQL = ListNameImportExport.getInsertLKPStaticDetailSql(listName,tableName,code,localizedDescCol,isActiveCol,isActiveColValue);
        
        IDataAccess dataAccess=AppServerThread.getCurrentThread().getDataAccess("PoeticDB");
        this.insertLKPDetailPrepareStmt = dataAccess.getPreparedStatement(insertLKPDetailSQL,"PoeticDB");
        this.updateLKPDetailPrepareStmt = dataAccess.getPreparedStatement(updateLKPStaticDetailSql,"PoeticDB");
        
    }
    
    private void insertListDetailForMappedTable(String listName){        
        AppServerThread th = (AppServerThread)Thread.currentThread();
        IDataAccess dataAccess = th.getDataAccess("PoeticDB"); 
        java.util.Date newDate = new java.util.Date();
        String newUpdReference = AppServerThread.getDataSecurityReferenceForCurrentThread();
        Long newUpdVersion = Long.valueOf(1);
        String systemLanguageCode = AppServer.getConfigProperty("PoeticAppServer.SystemLanguage").toUpperCase();
        if (systemLanguageCode.isEmpty()){
        	// This is for OCS-2014-22086 and OCS-2013-21560, the list name is REPORT_DESCRIPTION.
        	// During Poetic incremental installation, at the very beginning moment, before DB scripts started,
        	// database was not accessible. Note that AppServerConfiguration.properties was in the database.
        	// As a result, the system language was treated as empty.
        	
        	// If no language code, do NOT insert into LKP_STATIC_DATA_DETAIL.
        	insertLKPDetailPrepareStmt = null;
        	return;
        }
        
        try{
            insertLKPDetailPrepareStmt.setString(1,listName);
            insertLKPDetailPrepareStmt.setString(2,systemLanguageCode);
            insertLKPDetailPrepareStmt.setString(3,StaticLocalizationEntity.DEFAULT_CONTEXT_CODE);
            insertLKPDetailPrepareStmt.setString(4,"1");
            insertLKPDetailPrepareStmt.setString(5,StaticLocalizationEntity.getCurrentBuildNumber());
            insertLKPDetailPrepareStmt.setBigDecimal(6,new BigDecimal(0));
            insertLKPDetailPrepareStmt.setString(7,newUpdReference);
            insertLKPDetailPrepareStmt.setTimestamp(8, new java.sql.Timestamp(newDate.getTime()));
            insertLKPDetailPrepareStmt.setBigDecimal(9, new BigDecimal(String.valueOf(newUpdVersion)));
            insertLKPDetailPrepareStmt.setString(10, listName);
            insertLKPDetailPrepareStmt.setString(11,systemLanguageCode);
            insertLKPDetailPrepareStmt.setString(12,StaticLocalizationEntity.DEFAULT_CONTEXT_CODE);
            
            IDBAdapter dbAdap = AppServer.getDatabaseAdapter("PoeticDB");
            if(dbAdap.isUpperflag()){
	            insertLKPDetailPrepareStmt.setString(13, listName);
	            insertLKPDetailPrepareStmt.setString(14,AppServer.getConfigProperty("PoeticAppServer.SystemLanguage").toUpperCase());
	            insertLKPDetailPrepareStmt.setString(15,StaticLocalizationEntity.DEFAULT_CONTEXT_CODE);
            }
            
            insertLKPDetailPrepareStmt.addBatch();
        }catch(SQLException sqe){
            String description = (sqe.toString()+"Failed to execute SQL:"+insertLKPDetailPrepareStmt.toString());
            AppServer.logToServer(AppServer.ERROR_CHANNEL, description);
            dataAccess.rollback();
        }
    }
    
    private void updateListDetailForMappedTable(){
        AppServerThread th = (AppServerThread)Thread.currentThread();
        IDataAccess dataAccess = th.getDataAccess("PoeticDB");      
        try{
            updateLKPDetailPrepareStmt.addBatch();
        } catch(SQLException sqe){
            String description = (sqe.toString()+"Failed to execute SQL:"+updateLKPDetailPrepareStmt.toString());
            AppServer.logToServer(AppServer.ERROR_CHANNEL, description);
            dataAccess.rollback();
        }
    }
    
    private void executeBatch(){
        AppServerThread th = (AppServerThread)Thread.currentThread();
        IDataAccess dataAccess = th.getDataAccess("PoeticDB"); 
        try{
            if(insertLKPDetailPrepareStmt!=null){
                insertLKPDetailPrepareStmt.executeBatch();
                insertLKPDetailPrepareStmt.clearBatch();
            }
        
        }catch (BatchUpdateException bue) {
            String description = (bue.toString()+"  Failed to execute insert PrepareStatement Batch: "+insertLKPDetailPrepareStmt.toString());
            AppServer.logToServer(AppServer.ERROR_CHANNEL, description);
            dataAccess.rollback();
        }catch (SQLException sqe) {
            String description = (sqe.toString()+"  Failed to execute insert PrepareStatement Batch: "+insertLKPDetailPrepareStmt.toString());
            AppServer.logToServer(AppServer.ERROR_CHANNEL, description);
            dataAccess.rollback();
        }
        try{
           
            if(updateLKPDetailPrepareStmt !=null){
                updateLKPDetailPrepareStmt.executeBatch();
                updateLKPDetailPrepareStmt.clearBatch();
            }
        
        }catch (BatchUpdateException bue) {
            String description = (bue.toString()+"  Failed to execute update PrepareStatement Batch: "+updateLKPDetailPrepareStmt.toString());
            AppServer.logToServer(AppServer.ERROR_CHANNEL, description);
            dataAccess.rollback();
        }
        catch (SQLException sqe) {
            String description = (sqe.toString()+"  Failed to execute update PrepareStatement Batch: "+updateLKPDetailPrepareStmt.toString());
            AppServer.logToServer(AppServer.ERROR_CHANNEL, description);
            dataAccess.rollback();
        }finally{
            //      Finally commit all the inserts and udpates.
            if (insertLKPDetailPrepareStmt != null){
            	try{
            		insertLKPDetailPrepareStmt.close();
            	} catch (SQLException se){
            		// do nothing
            	}
            	insertLKPDetailPrepareStmt = null;
            }
            
            if (updateLKPDetailPrepareStmt != null){
            	// This update prepared statement only called executeBatch().
            	// If called executeUpdate(), then need to check
            	// AppServer.getDatabaseAdapter("PoeticDB").isResultSetCached()
            	try{
            		updateLKPDetailPrepareStmt.close();
            	} catch (SQLException se){
            		// do nothing
            	}
            	updateLKPDetailPrepareStmt = null;
            }
            AppServerThread.getDataAccessForCurrentThread().commit();
        }
    }
    
    public void updateCustomPropertiesCache() {
    	PoeticCacheManager.getCacheInstance().putIntoCache(PoeticCacheConstants.CACHE_NODE_CUSTOM_PROPERTY, "ISV_PROD_PROP_PUB_XREF_NUM", null);
    	PoeticCacheManager.getCacheInstance().putIntoCache(PoeticCacheConstants.CACHE_NODE_CUSTOM_PROPERTY, "USED_IN", null);
    	CustomPropertyCacheLoaderImpl customCache = new CustomPropertyCacheLoaderImpl();
    	customCache.loadData();
    }
}
